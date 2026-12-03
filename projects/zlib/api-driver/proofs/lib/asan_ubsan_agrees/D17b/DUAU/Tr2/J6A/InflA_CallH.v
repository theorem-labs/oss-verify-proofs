(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               4 border Require(s) re-pointed at the twin's D17b/ texts, 30 line(s) changed; nothing else differs *)
(* s5 (                ), seat of the Both/ layer,             the BOTH image's twin of                   (template md5
           ), a MIDDLE text (no machine step of its own: it applies my call_finA with the model's leave facts). DRAFT.
   The Require lines were pointed at the Both texts by                             WHAT CHANGES AGAINST THE TEMPLATE:
   ONE register premise of inflate_callA: `getr R 19 = zw flush` (the template: `getr R 22`), as call_finA and seat
   A2's laid call_stopA / call_loopA take it. Every other line, statement and proof, is the template's: no frame
   number, no address and no stale next stands in this text. The template's header follows. *)
(*                    the      tree's InflA_CallH.v at zlib 1.4: (1)       's PADC (InflCallC.padc_stmt's right side is wpadS): loopA_pad states the wpadS record, finA_relA takes the exit facts back with InflCallC.exitc_spadS and, at a return, CallG's finA record (InflCallC.ndfix's, ruling (b) for J6A) undoes wpadS by lfix_spad_wpadS, as J6U's Infl6C.inflate_call6 does; (2) inflate_callA takes the 1.4 registers (flush s6, SHB s5) and returns to ra & -2, as InflA_CallG.call_finA (laid r21) states *)
(* inflate() on ASan, G6 case R (g-residue,           ): the model side of the whole call, J6U's Infl6C.inflate_call6
   in ASan's names. The machine runs the loop on the padded entry record W1A s (cpA pd zc); loopA_pad is that run as
   the model's unpadded run, padded (      's PAD_OBLIV: padobl_ok, PADc), and finA_relA says that call_finA's
   (state, return code) at inflate's return, finA, is inflate_p's when the call asks no window. U's model lemmas are
   used at iaU v (cLA = Infl6C.cL, retvA = Infl6B.retv, needvA = Infl6B.needv by conversion). The model facts are J6U's
   named hypotheses (DISPATCH, ENTRYc, PADc).
   r2 (KEEP,          ): inflate_callA's read-through premise takes put1 <= NO (       's Q4), and its post's last
   conjunct keeps scr_keepA's bytes outside bodyXA0 and the window (InflA_CallG r4).
   rT (            ,           ,                  (1); g-residue's item 4): the loop is InflArmT6a.loop_stmtAT.
   rH (g-residue,           ,              (c)): the loop is InflLoopTH6a.loop_stmtATH HPS; inflate_callA takes
   InflA_CallF.hpkA (the heap fact read through; at the instance A_infwDispI.HPK_I). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvCall InflateInvC InflateInvW HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadOk InflatePadObliv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflLoopTH6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ModelA.
  Variable v : icvA.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v).

  (** the padded call the machine runs: the 4 bytes pd below the input, next_in at 4 *)
  Definition cpA (pd : list Z) (zc : ZCall) : icall := InflatePadObliv.cpad pd (InflCallC.cpad (icall_of_zcall zc)).

  (** the call's model facts (J6U's inflate_call6 premises) *)
  Definition callmA (s : inflate_state) (zc : ZCall) (pd : list Z) : Prop :=
    NI = zlength (zc_input zc) + 4 /\ NO = zc_avail_out zc /\ TOT0 = zs_total_out (zc_strm zc)
    /\ WN = arr_len (is_window s) /\ UIc s /\ WCL s /\ zcall_ok zc /\ NI < 2 ^ 31 /\ NO < 2 ^ 31
    /\ InflatePadOk.pad_bytes pd /\ ((NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0]).

  (** the padded entry's loop is the unpadded one, padded (zlib 1.4,       's PADC: InflCallC.wpadS's record, which
      is the plain last record padded but for total_in at Z_NEED_DICT) *)
  Lemma loopA_pad : forall s zc pd, callmA s zc pd ->
    pinvc NI NO WN TOT0 (W1A s (cpA pd zc))
    /\ inf_loop ivar_16 flush (W1A s (cpA pd zc))
       = (fst (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc))),
          InflatePadObliv.spad pd (InflCallC.wpadS (fst (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc))))
                                                   (snd (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc)))))).
  Proof.
    intros s zc pd (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    assert (Hn4 : zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI.
    change (W1A s (cpA pd zc)) with (InflatePadObliv.spad pd (wpad (W1M s (icall_of_zcall zc)))).
    split; [exact (InflatePadOk.pinvc_spad NI NO WN TOT0 pd _ PADB PI)|].
    assert (Eni : ic_next_in (icall_of_zcall zc) = 0) by reflexivity.
    rewrite (InflatePadOk.padobl_ok ivar_16 flush NI NO WN TOT0 pd (wpad (W1M s (icall_of_zcall zc))) ltac:(lia) ltac:(lia) PI
               ltac:(change (ir_next (w_r (wpad (W1M s (icall_of_zcall zc))))) with (ic_next_in (icall_of_zcall zc) + 4);
                     rewrite Eni; lia)
               ltac:(destruct PADR as [PS|PZ]; [left; exact PS | right; rewrite PZ;
                     exact (InflatePadOk.spad_zero_wpad (W1M s (icall_of_zcall zc)) (zc_input zc) eq_refl)])).
    rewrite (PADC ivar_16 flush (W1M s (icall_of_zcall zc))). reflexivity.
  Qed.

  (** finA at the loop's stop is inflate_p's result, when the call asks no window *)
  Lemma finA_relA : forall s zc pd ans, callmA s zc pd -> HEAD <= is_mode s <= MEM ->
    snd (inflate_p ivar_16 ans s zc flush) = None ->
    let '(stop, w') := inf_loop ivar_16 flush (W1A s (cpA pd zc)) in
    let '(wf, rcf) := finA v stop w' in
    fst (fst (inflate_p ivar_16 ans s zc flush)) = w_s wf
    /\ snd (fst (inflate_p ivar_16 ans s zc flush)) = zret_of_icall (InflCallC.cunpad (w_c wf)) rcf
    /\ (stop = SLeave -> needvA v (w_s w') (w_r w') = true -> is_window_blk (w_s w') <> None).
  Proof.
    intros s zc pd ans HC Hmode Hask.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    destruct (loopA_pad s zc pd HC) as (PI & EL).
    pose proof (InflCallC.inf_loop_exitc ivar_16 flush NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X. rewrite EL in X |- *. clear EL.
    rewrite (inflate_p_W1M ivar_16 ans s zc flush Hchk) in Hask |- *.
    pose proof (InflCallC.nd_tin_wrap ivar_16 flush (W1M s (icall_of_zcall zc))) as NDW.
    destruct (inf_loop ivar_16 flush (W1M s (icall_of_zcall zc))) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, Hask, NDW |- *.
    (* zlib 1.4 (      's PADC; ruling (b) for J6A): the exit facts back at the wpad record (InflCallC.exitc_spadS) *)
    apply (InflCallC.exitc_spadS pd _ _ _ _ stop (mkW s' c0' r0') NDW) in X.
    destruct stop as [|rc].
    - (* the leave: wpadS SLeave is wpad *)
      cbn [InflCallC.wpadS].
      rewrite InflCallC.wpad_mkW in X |- *. unfold InflatePadObliv.spad in X |- *.
      cbn [w_s w_c w_r] in X |- *.
      set (cp' := InflatePadObliv.cpad pd (InflCallC.cpad c0')) in *. set (r' := InflCallC.rpad r0') in *.
      destruct X as (LR & SI & BI & CK & EQ).
      pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
      cbn [finA w_s w_c w_r slA clA].
      pose proof RIv as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & (Rout & Rol) & Rcp & Rbt & Rhd).
      assert (E_o : ir_out r' = ir_out r0') by reflexivity. assert (E_l : ir_left r' = ir_left r0') by reflexivity.
      assert (E_i : ir_in r' = ir_in r0' + 4) by reflexivity. assert (E_p : ir_put r' = ir_put r0') by reflexivity.
      assert (Xin0 : ir_in r0' = NI - 4) by lia.
      assert (Bout : 0 <= ir_out r0' - ir_left r0' < 2 ^ 32) by lia.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR_fields c0' r0') as (Q01 & Q02 & Q03 & Q04 & Q05 & Q06 & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR_fields s' r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
      unfold inf_leave_p in Hask |- *. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.RESTORE_eq in Hask |- *. cbn [w_s w_c w_r] in Hask |- *.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.needv_leave_need (iaU v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r0') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0' r0') r0' Q04) as NL.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_flush (iaU v)) with flush in NL. rewrite NL in Hask |- *.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r0') with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') in Hask |- *.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.needv (iaU v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') r0') with (needvA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') r') in Hask |- *.
      assert (EN0 : needvA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') r' = needvA v s' r') by (unfold needvA; rewrite Y3, Y11; reflexivity).
      rewrite EN0 in Hask |- *.
      (* the unpadded leave_tail, in the padded names *)
      assert (ELT : forall s5,
                leave_tail flush s5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0' r0') r0'
                = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r',
                   zret_of_icall (InflCallC.cunpad (cLA v s5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r')) (retvA v r'))).
      { intros s5. subst cp' r'. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cR_padq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL_padq.
        change (cLA v s5 (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0' r0'))) (InflCallC.rpad r0'))
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL (iaU v) s5 (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0' r0'))) (InflCallC.rpad r0')).
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL_padq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.zret_cunpadq.
        change (retvA v (InflCallC.rpad r0')) with (retvA v r0').
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.leave_tail_eq (iaU v) flush s5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c0' r0') r0' Q01 Q04 Q03 Xin0 Bout). }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.cL_fields (iaU v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR_fields cp' r') as (_ & _ & _ & _ & _ & P06 & _).
      assert (EoX : ic_outbuf (cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r') = ic_outbuf c0') by exact (eq_trans K7 P06).
      unfold slA, clA. cbn [w_s w_c w_r]. rewrite EoX.
      destruct (needvA v s' r') eqn:EN.
      + (* updatewindow, the window set (a None window would ask) *)
        rewrite Y15 in Hask |- *.
        destruct (is_window_blk s') as [wb|] eqn:EWB; [| exfalso; discriminate Hask].
        cbn [fst snd].
        rewrite Q06, Q03, Q04. rewrite (wrap32_id (ir_out r0' - ir_left r0')) by lia.
        unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
        assert (HWN : WN <> 0) by (intros E; pose proof (proj1 WNiff E) as X0; rewrite EWB in X0; discriminate X0).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.srng_win s' SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
        pose proof SR as SRy. unfold SRNGq in SRy. destruct SRy as (_ & _ & _ & _ & _ & _ & _ & _ & Swbits & _).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_core_eq (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (ic_outbuf c0') (ir_put r0') (ir_out r0' - ir_left r0')
                   ltac:(rewrite Y6; lia)
                   ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_ws; rewrite Y11, Y6; destruct WP as [E|E]; [exfalso; exact (HWN E) | rewrite <- E; exact Wsz])
                   ltac:(rewrite Y13, Y11; split; [lia | intros E; apply (Wle E)])
                   ltac:(rewrite Y12, Y11; split; [lia | intros E; apply (Wle E)])
                   ltac:(lia)).
        rewrite (ELT _).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL_uwc (iaU v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r' (ic_outbuf c0') (ir_put r0')
                    (ir_out r0' - ir_left r0')) as [EsU EcU].
        assert (EcU' : cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (ic_outbuf c0') (ir_put r0') (ir_out r0' - ir_left r0'))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r' = cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s' r') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR cp' r') r') by exact EcU.
        rewrite EsU, EcU'. cbn [fst snd w_s w_c].
        split; [reflexivity|]. split; [reflexivity|]. intros _ _. discriminate.
      + (* no updatewindow *)
        cbn [fst snd]. rewrite (ELT _). cbn [fst snd w_s w_c].
        split; [reflexivity|]. split; [reflexivity|]. intros _ X0. discriminate X0.
    - (* the return (ruling (b)): finA's record is InflCallC.ndfix's, which undoes wpadS (lfix_spad_wpadS) *)
      cbn [finA fst snd].
      assert (EF : InflCallC.ndfix rc (InflatePadObliv.spad pd (InflCallC.wpadS (SRet rc) (mkW s' c0' r0')))
                   = InflatePadObliv.spad pd (wpad (mkW s' c0' r0')))
        by exact (InflCallC.lfix_spad_wpadS pd (SRet rc) (mkW s' c0' r0') NDW).
      rewrite EF. rewrite InflCallC.wpad_mkW. unfold InflatePadObliv.spad. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.zret_cunpadq|].
      intros X0; discriminate X0.
  Qed.
End ModelA.

Section BndA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation CSP := (ca_CSP v).

  (** lv_bndA at the leave, from the loop's exit ranges and the loop post's LXA *)
  Lemma lv_bnd_ofA : forall w', LRNGq NI NO WN TOT0 w' -> LXA v w' -> lv_bndA v (w_s w') (w_c w') (w_r w').
  Proof.
    intros [s c r] LR HX. cbn [w_s w_c w_r]. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & _).
    pose proof (ia_I0 v C) as (_ & _ & CI3). pose proof (ia_P0 v C) as (_ & _ & CP3).
    pose proof (ia_WB v C) as (_ & _ & CW3).
    assert (HWN : 0 <= WN <= 2 ^ 23) by (destruct CW3 as [(E & _)|(E & _)]; lia). clear CW3.
    unfold SRNGq in SR. destruct SR as (Smode & Slast & _ & _ & Sflags & _ & Scheck & Stotal & _).
    unfold HEAD, SYNC in Smode.
    destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Cout & Ctin & Ctout & _).
    destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & (Rout & Rol) & Rcp & (Rb0 & Rb1) & (Rh0 & Rh1)).
    destruct WI as (_ & _ & _ & Wsz).
    assert (Hws : 0 <= is_wsize s < 2 ^ 31) by (destruct Wsz as [E|E]; rewrite E; lia). clear Wsz.
    unfold LXA in HX. cbv zeta in HX. cbn [w_s w_c w_r] in HX.
    destruct HX as (Xwrap & _ & _ & _ & _ & Xret & _).
    assert (Hw8 : 0 <= is_wrap s < 8) by (destruct Xwrap as [[[E|E]|[E _]]|[E|[E|[E|E]]]]; rewrite E; lia). clear Xwrap.
    assert (Hh : ir_hold r < 2 ^ 64)
      by (eapply Z.lt_le_trans; [exact Rh1 | apply Z.pow_le_mono_r; lia]).
    unfold lv_bndA. repeat match goal with |- _ /\ _ => split end; try lia.
    intros i Hi. apply Cout. lia.
  Qed.

  (** uw_preA at the leave: the model's window facts (the window set, WN within 2 ^ 15 as CAR has it) and the
      output's and window's footprint *)
  Lemma uw_pre_ofA : forall (RNG : footprint) (w' : iw),
    LRNGq NI NO WN TOT0 w' -> sinv (w_s w') -> LXA v w' -> WN <= 2 ^ 15 -> is_window_blk (w_s w') <> None ->
    (0 < WN -> CalleeF6a.win_shad_rng RNG WB WN) ->
    (forall P n, P0 <= P -> P + n <= P0 + NO -> 0 < n -> CalleeF6a.win_shad_rng RNG P n) ->
    (P0 + NO <= CSP - IA_CSTK \/ CSP <= P0) -> rng RNG P0 NO ->
    uw_preA v RNG w'.
  Proof.
    intros RNG [s c r] LR SI HX W15 WBS WSW WSO HPC ROUT. cbn [w_s w_c w_r] in *.
    apply LRNGq_iff in LR. destruct LR as (_ & _ & RI & WI & _).
    pose proof (ia_P0 v C) as (_ & _ & CP3).
    destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & (Rout & Rol) & Rcp & _).
    destruct WI as (WL & WP & WNiff & Wsz).
    destruct SI as ((Wh0 & Wh1) & (Wn0 & Wn1) & _).
    unfold LXA in HX. cbv zeta in HX. cbn [w_s w_c w_r] in HX.
    destruct HX as (_ & (_ & XWN) & _).
    assert (HWN : WN <> 0) by (intros E; exact (WBS (proj1 WNiff E))).
    assert (Hb1 : 1 <= is_wbits s /\ WN = 2 ^ is_wbits s) by (destruct XWN as [E|E]; [exfalso; exact (HWN E) | exact E]).
    destruct Hb1 as (Hb1 & EWb).
    assert (Hb15 : is_wbits s <= 15).
    { destruct (Z_le_gt_dec (is_wbits s) 15) as [L|L]; [exact L|].
      exfalso. pose proof (Z.pow_le_mono_r 2 16 (is_wbits s) ltac:(lia) ltac:(lia)) as P. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL_fields (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r) as (_ & _ & _ & _ & F5 & _ & _ & F8 & _ & F10).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL_fields2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r) as (G1 & G2 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR_fields s r) as (_ & _ & _ & _ & _ & Y6 & _ & _ & _ & _ & Y11 & Y12 & Y13 & Y14 & _).
    unfold uw_preA, slA. cbn [w_s w_c w_r]. rewrite F5, F8, F10, G1, G2, Y6, Y11, Y12, Y13, Y14.
    clear XWN WP WNiff.
    split; [lia|]. split; [exact EWb|]. split; [lia|]. split; [exact WL|]. split; [exact Wsz|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [apply WSW; lia|]. split; [intros Hc; apply WSO; lia|]. split; [exact HPC|].
    eapply rng_sub; [exact ROUT | lia | lia].
  Qed.
End BndA.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section CallH.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : InflLoopTH6a.loop_stmtATH HPS.   (* rH: the T-variant loop with the heap fact read through *)
  Hypothesis HD0 : ca_hd v = 0.   (* InflCtx6a r10: no gz_header, as the loop statement asks *)
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmt.auwA_enterW.
  Hypothesis UWF : A_updwinStmt.auwA_from_win.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** inflate() from __asan_stack_malloc_0's return to its own return, case R (no window asked): call_finA, with the
      model's leave facts discharged (lv_bnd_ofA, uw_pre_ofA) and the result related to inflate_p (finA_relA) *)
  Theorem inflate_callA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (zc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZCall) (pd : list Z)
                                 (ans : option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk * (Z -> Z))) (R : bvmap 5 word) (M : word -> option byte)
                                 (flagp : Z),
    callmA v s zc pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 ans s zc flush) = None ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.rfull R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s (cpA pd zc) M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    (* THE BOTH IMAGE (s5): flush in s3 (x19), the shadow base in s5 (x21); the template (zlib 1.4 on ASan): flush in
       s6 (x22). It is call_finA's premise (InflA_CallG) and seat A2's laid call_stopA's *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA -> sp < 2 ^ 47 -> 0 < ZA -> 0 < ZF ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkpA v RNG flagp ->
    (* read through the body's frame (r2,        's Q4: the loop's put is at most NO) *)
    (forall (M2 : word -> option byte) (put1 : Z),
       put1 <= NO ->
       (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallF.bodyXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (* rH: the heap fact read through the entry's change and the loop's frame *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallF.hpkA v HPS RNG M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)))) ->
    (* the window's size (CAR's wbits <= 15) and the output's and window's footprint *)
    WN <= 2 ^ 15 -> (0 < WN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG WB WN) ->
    (forall P n, P0 <= P -> P + n <= P0 + NO -> 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n) ->
    (P0 + NO <= CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK \/ CSP <= P0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P0 NO ->
    let '(stop, w') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)) in
    let '(wf, rcf) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallG.finA v stop w' in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG
      (fun ms' => exists (R' : bvmap 5 word) (M' : word -> option byte),
         ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF M' NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom
         (* the model *)
         /\ fst (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 ans s zc flush)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wf
         /\ snd (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 ans s zc flush)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.zret_of_icall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.cunpad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c wf)) rcf
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0 w' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.sinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w')
         /\ (forall rc0, stop = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SRet rc0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w'))
         (* the machine *)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMANS v wf M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (rcf mod 2 ^ 64)
         /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 q))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallF.bodyXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) (bv_unsigned x) ->
                              ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x)
         /\ (forall x, M x <> None -> M' x <> None)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M' flagp
         (* r2 (KEEP): scr_keepA's bytes outside bodyXA0 and the window (InflA_CallG r4) *)
         /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallF.bodyXA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s (cpA pd zc)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) (bv_unsigned x) ->
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> ~ (WB <= bv_unsigned x < WB + WN) -> M' x = M x))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom).
  Proof.
    intros RNG s zc pd ans R M flagp HC Hmode Hask HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC Hsp
      HZA HZF HX FKP KEEP HPK W15 WSW WSO HPC ROUT.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    destruct (loopA_pad v ENTRYC PADC s zc pd HC) as (PI & _).
    pose proof (InflCallC.inf_loop_exitc ivar_16 flush NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X.
    pose proof (finA_relA v DISPATCH ENTRYC PADC s zc pd ans HC Hmode Hask) as FR.
    pose proof HUI as ((_ & (Bb & Bh) & _) & _).
    assert (Hbits : 0 <= is_bits s < 64) by lia.
    assert (Hhold : 0 <= is_hold s < 2 ^ 64)
      by (split; [lia | eapply Z.lt_le_trans; [exact (proj2 Bh) | apply Z.pow_le_mono_r; lia]]).
    assert (Hni : ic_next_in (cpA pd zc) = 4) by reflexivity.
    assert (Hno : ic_next_out (cpA pd zc) = 0) by reflexivity.
    assert (Hai : ic_avail_in (cpA pd zc) = NI - 4)
      by (change (ic_avail_in (cpA pd zc)) with (zlength (zc_input zc)); lia).
    assert (Hao : ic_avail_out (cpA pd zc) = NO) by (change (ic_avail_out (cpA pd zc)) with (zc_avail_out zc); lia).
    pose proof (call_finA v C HPS LOOPTH HD0 ADLER CRC MC UWW UWF RNG s (cpA pd zc) R M flagp HRF FP HM Csv WSH G2 G8 G9
                  G18 G21 G25 G10 G3 G4 HK0 HKN HKC Hsp HZA HZF Hmode Hhold Hbits Hni Hno Hai Hao HX PI FKP KEEP HPK) as CF.
    destruct (inf_loop ivar_16 flush (W1A s (cpA pd zc))) as [stop w'] eqn:EQL.
    cbn [fst snd] in X. destruct X as (LR & SI & _ & _ & _).
    destruct (finA v stop w') as [wf rcf] eqn:EF.
    destruct FR as (FR1 & FR2 & FR3).
    assert (MODEL : stop = SLeave -> LXA v w' -> same_blocksA (w_s (W1A s (cpA pd zc))) (w_s w') ->
                    lv_bndA v (w_s w') (w_c w') (w_r w') /\ (needvA v (w_s w') (w_r w') = true -> uw_preA v RNG w')).
    { intros Hs HXw _. split; [exact (lv_bnd_ofA v C w' LR HXw)|].
      intros NV. exact (uw_pre_ofA v C RNG w' LR SI HXw W15 (FR3 Hs NV) WSW WSO HPC ROUT). }
    specialize (CF MODEL).
    assert (PUTB : ir_put (w_r w') <= NO).
    { clear - LR. unfold LRNGq in LR. cbv zeta in LR.
      destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P1 & P2 & P3 & _). lia. }
    specialize (CF PUTB).
    eapply evtF_mono; [exact CF|].
    intros ms' (R' & M' & EMS & HLX & HLS & HNX & HLM & D2 & D10 & Dsv & D3 & D4 & FRM & GR & FKF).
    exists R', M'. split; [exact EMS|].
    split; [exact FR1|]. split; [exact FR2|]. split; [exact LR|]. split; [exact SI|]. split; [exact HLX|].
    split; [exact HLS|]. split; [exact HNX|]. split; [exact HLM|]. split; [exact D2|]. split; [exact D10|].
    split; [exact Dsv|]. split; [exact D3|]. split; [exact D4|]. split; [exact FRM|]. split; [exact GR | exact FKF].
  Qed.
End CallH.
End FXG.
