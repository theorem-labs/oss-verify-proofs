(*                    the      tree's InflA_CallWm.v with       's 1.4 PADC (InflCallC.padc_stmt's right side is wpadS): the leave is destructed first and wpadS SLeave reduces to wpad; InflA_CallH.loopA_pad states the wpadS form *)
(* inflate() on ASan, G6 cases G / D (g-residue,           ): the model side of a call that asks a window, in the
   machine's terms (the twin of the asking half of U's Infl6C.inflate_callW6, and of InflA_CallH.finA_relA's leave):
   when inflate_p asks (snd = Some sz), the padded loop the machine runs leaves, leave_need holds, the state has no
   window (so WN = 0), and the ask is the window's size at the leave's wbits; the unpadded loop's stop is exported
   for the model's leave lemmas (U's SEQ_INFL16D, lv_pre_leave). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvCall InflateInvC InflateInvW HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePadOk InflatePadObliv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflFr6a InflA_LvR3a InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_En5a.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*            the value its imports gave it, now text-local (           ) *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ModelW.
  Variable v : icvA.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v).

  (** an asking call: the loop leaves with leave_need and no window, and asks 2 ^ wbits *)
  Lemma loopW_factsA : forall s zc pd ans sz, callmA v s zc pd -> HEAD <= is_mode s <= MEM ->
    snd (inflate_p ivar_16 ans s zc flush) = Some sz ->
    exists s0 c0 r0,
      inf_loop ivar_16 flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s0 c0 r0)
      /\ inf_loop ivar_16 flush (InflA_En5a.W1A s (cpA pd zc))
         = (SLeave, mkW s0 (InflatePadObliv.cpad pd (InflCallC.cpad c0)) (InflCallC.rpad r0))
      /\ needvA v s0 (InflCallC.rpad r0) = true /\ is_window_blk s0 = None /\ WN = 0
      /\ sz = mul32 (shl32 1 (is_wbits s0)) 1
      /\ LRNGq NI NO WN TOT0 (mkW s0 (InflatePadObliv.cpad pd (InflCallC.cpad c0)) (InflCallC.rpad r0))
      /\ sinv s0
      (* the unpadded leave's facts (inf_leave_p's branch) *)
      /\ leave_need flush (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0 = true /\ is_window_blk (Infl6B.sR s0 r0) = None.
  Proof.
    intros s zc pd ans sz HC Hmode Hask.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    destruct (loopA_pad v ENTRYC PADC s zc pd HC) as (PI & EL).
    pose proof (InflCallC.inf_loop_exitc ivar_16 flush NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X. rewrite EL in X |- *. clear EL.
    rewrite (inflate_p_W1M ivar_16 ans s zc flush Hchk) in Hask.
    destruct (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc))) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, Hask |- *.
    (* zlib 1.4 (                 ): the asking call leaves, and InflCallC.wpadS SLeave is wpad (PADC's 1.4 right side) *)
    destruct stop as [|rc]; [| exfalso; cbn in Hask; discriminate Hask].
    cbn [InflCallC.wpadS] in X |- *.
    rewrite InflCallC.wpad_mkW in X |- *. unfold InflatePadObliv.spad in X |- *.
    cbn [w_s w_c w_r] in X |- *.
    destruct X as (LR & SI & _ & _ & _).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (_ & _ & _ & WI & _).
    pose proof (Infl6B.cR_fields c0' r0') as (_ & _ & _ & Q04 & _).
    pose proof (Infl6B.sR_fields s' (InflCallC.rpad r0')) as (_ & _ & Y3 & _ & _ & Y6 & _ & _ & _ & _ & Y11 & _ & _ & _ & Y15).
    unfold inf_leave_p in Hask. rewrite Infl6B.RESTORE_eq in Hask. cbn [w_s w_c w_r] in Hask.
    pose proof (Infl6B.needv_leave_need (iaU v) (Infl6B.sR s' r0') (Infl6B.cR c0' r0') r0' Q04) as NL.
    change (InflCtx6.cv_flush (iaU v)) with flush in NL. rewrite NL in Hask.
    change (Infl6B.sR s' r0') with (Infl6B.sR s' (InflCallC.rpad r0')) in Hask.
    change (Infl6B.needv (iaU v) (Infl6B.sR s' (InflCallC.rpad r0')) r0')
      with (needvA v (Infl6B.sR s' (InflCallC.rpad r0')) (InflCallC.rpad r0')) in Hask.
    assert (EN0 : needvA v (Infl6B.sR s' (InflCallC.rpad r0')) (InflCallC.rpad r0') = needvA v s' (InflCallC.rpad r0'))
      by (unfold needvA; rewrite Y3, Y11; reflexivity).
    rewrite EN0 in Hask.
    destruct (needvA v s' (InflCallC.rpad r0')) eqn:EN; [| exfalso; cbn in Hask; discriminate Hask].
    rewrite Y15 in Hask.
    destruct (is_window_blk s') as [wb|] eqn:EWB; [exfalso; cbn in Hask; discriminate Hask|].
    cbn [snd] in Hask. injection Hask as Esz.
    unfold WINV in WI. destruct WI as (_ & _ & WNiff & _).
    exists s', c0', r0'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact EN|]. split; [exact EWB|].
    split; [apply (proj2 WNiff); exact EWB|]. split; [symmetry; exact Esz|].
    split; [exact LR|]. split; [exact SI|].
    split; [rewrite NL; exact EN0 | exact Y15].
  Qed.

  (** the denied call's result (no answer): the MEM return over the RESTOREd leave *)
  Lemma loopW_denyA : forall s zc s0 c0 r0, HEAD <= is_mode s <= MEM ->
    inf_loop ivar_16 flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s0 c0 r0) ->
    leave_need flush (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0 = true -> is_window_blk (Infl6B.sR s0 r0) = None ->
    fst (inflate_p ivar_16 None s zc flush)
    = (iset_mode (Infl6B.sR s0 r0) MEM, zret_of_icall (Infl6B.cR c0 r0) Z_MEM_ERROR).
  Proof.
    intros s zc s0 c0 r0 Hmode EQL LN EW.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 None s zc flush Hchk), EQL. cbn [fst snd].
    unfold inf_leave_p. rewrite Infl6B.RESTORE_eq. cbn [w_s w_c w_r]. rewrite LN, EW. reflexivity.
  Qed.

  (** the same call granted block b with bytes g: the fresh window, updatewindow's copy, then leave_tail (case G) *)
  Lemma loopW_grantA : forall s zc s0 c0 r0 b g, HEAD <= is_mode s <= MEM ->
    inf_loop ivar_16 flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s0 c0 r0) ->
    leave_need flush (Infl6B.sR s0 r0) (Infl6B.cR c0 r0) r0 = true -> is_window_blk (Infl6B.sR s0 r0) = None ->
    fst (inflate_p ivar_16 (Some (b, g)) s zc flush)
    = leave_tail flush
        (uw_core (uw_fresh (Infl6B.sR s0 r0) b g) (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
                 (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
        (Infl6B.cR c0 r0) r0.
  Proof.
    intros s zc s0 c0 r0 b g Hmode EQL LN EW.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 (Some (b, g)) s zc flush Hchk), EQL. cbn [fst snd].
    unfold inf_leave_p. rewrite Infl6B.RESTORE_eq. cbn [w_s w_c w_r]. rewrite LN, EW. reflexivity.
  Qed.
End ModelW.
