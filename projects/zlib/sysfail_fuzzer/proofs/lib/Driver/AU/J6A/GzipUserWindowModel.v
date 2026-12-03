(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi
  InflateInv InflateInvCall InflateInvC InflateInvW HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk InflatePadObliv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR3aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipUserBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ModelW.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA.
  Hypothesis DISPATCH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.entryc_stmt.
  Hypothesis PADC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_stmt.
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation flush := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_flush v).

   
  Lemma loopW_factsA : forall s zc pd ans sz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipUserBody.callmA v s zc pd -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM ->
    snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans s zc flush) = Some sz ->
    exists s0 c0 r0,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvApi.W1M s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall_of_zcall zc)) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s0 c0 r0)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipUserBody.cpA pd zc))
         = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflatePadObliv.cpad pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.cpad c0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.rpad r0))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputLvR3aAU.needvA v s0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.rpad r0) = true /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s0 = None /\ WN = 0
      /\ sz = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mul32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.shl32 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s0)) 1
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.LRNGq NI NO WN TOT0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflatePadObliv.cpad pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.cpad c0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.rpad r0))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.sinv s0
       
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.leave_need flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0) r0 = true /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) = None.
  Proof.
    intros s zc pd ans sz HC Hmode Hask.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    destruct (loopA_pad v ENTRYC PADC s zc pd HC) as (PI & EL).
    pose proof (InflCallC.inf_loop_exitc ivar_16 flush NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X. rewrite EL in X |- *. clear EL.
    rewrite (inflate_p_W1M ivar_16 ans s zc flush Hchk) in Hask.
    destruct (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc))) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, Hask |- *.
     
    destruct stop as [|rc]; [| exfalso; cbn in Hask; discriminate Hask].
    cbn [InflCallC.wpadS] in X |- *.
    rewrite InflCallC.wpad_mkW in X |- *. unfold InflatePadObliv.spad in X |- *.
    cbn [w_s w_c w_r] in X |- *.
    destruct X as (LR & SI & _ & _ & _).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (_ & _ & _ & WI & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR_fields c0' r0') as (_ & _ & _ & Q04 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR_fields s' (InflCallC.rpad r0')) as (_ & _ & Y3 & _ & _ & Y6 & _ & _ & _ & _ & Y11 & _ & _ & _ & Y15).
    unfold inf_leave_p in Hask. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.RESTORE_eq in Hask. cbn [w_s w_c w_r] in Hask.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.needv_leave_need (iaU v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' r0') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0' r0') r0' Q04) as NL.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_flush (iaU v)) with flush in NL. rewrite NL in Hask.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' r0') with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' (InflCallC.rpad r0')) in Hask.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.needv (iaU v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' (InflCallC.rpad r0')) r0')
      with (needvA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' (InflCallC.rpad r0')) (InflCallC.rpad r0')) in Hask.
    assert (EN0 : needvA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s' (InflCallC.rpad r0')) (InflCallC.rpad r0') = needvA v s' (InflCallC.rpad r0'))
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

   
  Lemma loopW_denyA : forall s zc s0 c0 r0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvApi.W1M s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall_of_zcall zc)) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s0 c0 r0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.leave_need flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0) r0 = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) = None ->
    fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 None s zc flush)
    = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.zret_of_icall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_MEM_ERROR).
  Proof.
    intros s zc s0 c0 r0 Hmode EQL LN EW.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 None s zc flush Hchk), EQL. cbn [fst snd].
    unfold inf_leave_p. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.RESTORE_eq. cbn [w_s w_c w_r]. rewrite LN, EW. reflexivity.
  Qed.

   
  Lemma loopW_grantA : forall s zc s0 c0 r0 b g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvApi.W1M s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall_of_zcall zc)) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s0 c0 r0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.leave_need flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0) r0 = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) = None ->
    fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (Some (b, g)) s zc flush)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.leave_tail flush
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_core (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.uw_fresh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR s0 r0) b g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r0 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0))))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR c0 r0) r0.
  Proof.
    intros s zc s0 c0 r0 b g Hmode EQL LN EW.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 (Some (b, g)) s zc flush Hchk), EQL. cbn [fst snd].
    unfold inf_leave_p. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.RESTORE_eq. cbn [w_s w_c w_r]. rewrite LN, EW. reflexivity.
  Qed.
End ModelW.
