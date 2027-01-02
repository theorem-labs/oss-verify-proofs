(*                    the      tree's InflA_CallWb.v with my 1.4 edition's code facts only: the 1.4 registers (flush s6, SHB s5) and updatewindow's entry vector (s4, s6, s10 free; as the laid InflA_CallW.call_uwcA). The PADC hypothesis stays InflCallC.padc_stmt (      's 1.4 form), and wbits <= 15 from CAR (car_p) stays: the driver is ivar_16 *)
(* inflate() on ASan, G6 cases G / D (g-residue,           ): the machine run to updatewindow's entry for a call that
   asks a window, with the model's facts the UWC socket's PRE asks of the leave's state (InflA_CallG.slA): no window,
   no window sizes, 8 <= wbits <= 15 (InfcWb0.askwb; CAR at the denied result, InflateCarInflate.car_p), WDW, the
   copy's range. call_uwcA (InflA_CallW) with loopW_factsA (InflA_CallWm) discharging its model premise, U's
   Infl6C.inflate_callW6 in ASan's terms.
   rT (            ,           ,                  (1); g-residue's item 4): the loop is InflArmT6a.loop_stmtAT.
   rH (g-residue,           ,              (c)): the loop is InflLoopTH6a.loop_stmtATH HPS; inflate_call_uwA takes
   InflA_CallF.hpkA (the heap fact read through; at the instance A_infwDispI.HPK_I). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvCall InflateInvC InflateInvW HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePadOk InflatePadObliv InflateCarDef InflateCarInflate InfcWb0 InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflFr6a InflA_En1a InflA_En5a InflA_Lv5a InflA_LvR3a InflA_LvR5a InflA_CallB InflA_CallF InflA_CallG InflA_CallH InflA_CallW InflA_CallWm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a InflLoopTH6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the leave's state keeps the window's fields, wbits, sane and the mode *)
Lemma sL_winW : forall s c r,
  let x := Infl6C.sL (Infl6B.sR s r) c r in
  is_window_blk x = is_window_blk s /\ is_window x = is_window s /\ is_wsize x = is_wsize s
  /\ is_whave x = is_whave s /\ is_wnext x = is_wnext s /\ is_wbits x = is_wbits s /\ is_sane x = is_sane s
  /\ is_mode x = is_mode s.
Proof.
  intros s c r. cbv zeta. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR.
  destruct (Infl6B.noupd _ _); destruct s; repeat split; reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallWb.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : InflLoopTH6a.loop_stmtATH HPS.   (* rH: the T-variant loop with the heap fact read through *)
  Hypothesis HD0 : ca_hd v = 0.   (* InflCtx6a r10: no gz_header, as the loop statement asks *)
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** an asking call from stack_malloc's return to updatewindow's entry, with the leave's model facts *)
  Theorem inflate_call_uwA : forall (RNG : footprint) (s : inflate_state) (zc : ZCall) (pd : list Z)
                                    (ans : option (Prog.blk * (Z -> Z))) (sz : Z) (R : bvmap 5 word)
                                    (M : word -> option byte) (flagp : Z),
    callmA v s zc pd -> HEAD <= is_mode s <= MEM -> InflateCarDef.CAR s ->
    snd (inflate_p ivar_16 ans s zc flush) = Some sz ->
    rfull R -> IAFP v RNG -> CMEMA v s (cpA pd zc) M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->   (* zlib 1.4: flush s6, SHB s5 *)
    0 < FK -> NF = FK -> CSP = FA -> 0 < ZA -> 0 < ZF ->
    LXA v (W1A s (cpA pd zc)) ->
    (forall (M2 : word -> option byte) (put1 : Z),
       put1 <= NO ->
       (forall x : word, ~ bodyXA v (ir_put (w_r (W1A s (cpA pd zc)))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> fkfA v M2 flagp /\ ck_tabs_shz0 M2) ->
    (* rH: the heap fact read through the entry's change and the loop's frame *)
    hpkA v HPS RNG M (ir_put (w_r (W1A s (cpA pd zc)))) ->
    exists s0 c0 r0,
      let w' := mkW s0 (InflatePadObliv.cpad pd (InflCallC.cpad c0)) (InflCallC.rpad r0) in
      let r1 := InflCallC.rpad r0 in let copy := ir_out r1 - ir_left r1 in let sl := slA w' in
      (* the model *)
      inf_loop ivar_16 flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s0 c0 r0)
      /\ inf_loop ivar_16 flush (W1A s (cpA pd zc)) = (SLeave, w')
      /\ sz = mul32 (shl32 1 (is_wbits s0)) 1
      /\ fst (inflate_p ivar_16 None s zc flush)
         = (iset_mode (Infl6B.sR s0 r0) MEM, zret_of_icall (Infl6B.cR c0 r0) Z_MEM_ERROR)
      (* r1 (case G): a grant of block b with bytes g *)
      /\ (forall b g, fst (inflate_p ivar_16 (Some (b, g)) s zc flush)
            = leave_tail flush
                (uw_core (uw_fresh (Infl6B.sR s0 r0) b g) (ic_outbuf (Infl6B.cR c0 r0)) (ic_next_out (Infl6B.cR c0 r0))
                         (wrap32 (ir_out r0 - ic_avail_out (Infl6B.cR c0 r0))))
                (Infl6B.cR c0 r0) r0)
      /\ LRNGq NI NO WN TOT0 w' /\ sinv s0 /\ LXA v w' /\ same_blocksA (w_s (W1A s (cpA pd zc))) s0
      (* the socket's facts at the leave's state *)
      /\ is_window_blk sl = None /\ WB = 0 /\ WN = 0 /\ is_wsize sl = 0 /\ is_whave sl = 0 /\ is_wnext sl = 0
      /\ arr_len (is_window sl) = 0 /\ 8 <= is_wbits sl <= 15 /\ InflateIeq.WDW sl
      /\ 0 <= copy < 2 ^ 31 /\ copy <= ir_put r1 /\ 0 <= ir_put r1 <= NO
      (* the machine, at updatewindow's entry (call_uwcA) *)
      (* zlib 1.4 (                 ; InflA_CallW): s4 (x20), s6 (x22), s10 (x26) free *)
      /\ exists (n0 rt : Z) (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word) (M4 : word -> option byte),
           mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom)
             (mkst (mkR (zw lv5_RU) (zw CSP) (getr R0 3) (getr R0 4) y5 y6 y7 (zw sp) (zw FA) (zw ZP)
                        (zw (P0 + ir_put r1)) (zw copy) y13 y14 y15 y16 y17 (zw ZP) (zw (ir_left r1)) y20 (zw SHB) y22
                        (zw (ir_ret r1)) (zw (shadow_of NF)) (zw NF) y26 (zw (ir_have r1)) y28 y29 y30 y31)
                   (zw AddrA.f_updatewindow) M4 s6a_rom)
           /\ LMEMA v (mkW sl (clA v w') (irset_ret (irset_next r1 n0) rt)) M4
           /\ (forall x : word, ~ bodyXA v (ir_put (w_r (W1A s (cpA pd zc)))) (ir_put r1) (bv_unsigned x) -> M4 x = M x)
           /\ (forall x, M x <> None -> M4 x <> None)
           /\ fkfA v M4 flagp /\ ck_tabs_shz0 M4
           /\ (forall x : word, ~ bodyXA0 v (ir_put (w_r (W1A s (cpA pd zc)))) (ir_put r1) (bv_unsigned x) ->
                                scr_keepA v (bv_unsigned x) -> M4 x = M x).
  Proof.
    intros RNG s zc pd ans sz R M flagp HC Hmode CARs Hask HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC
      HZA HZF HX KEEP HPK.
    pose proof HC as (ENI & ENO & ETOT & EWN & HUI & WCLs & ZC & HNI & HNO & PADB & PADR).
    pose proof (zlength_nonneg (zc_input zc)) as Z0. pose proof (zcall_NO zc ZC) as HNO0.
    destruct (loopW_factsA v DISPATCH ENTRYC PADC s zc pd ans sz HC Hmode Hask)
      as (s0 & c0 & r0 & EL0 & EL & NV & EWB & HWN & Esz & LR & SI & LN & EWR).
    pose proof (loopW_denyA v s zc s0 c0 r0 Hmode EL0 LN EWR) as EDEN.
    exists s0, c0, r0. cbv zeta.
    set (w' := mkW s0 (InflatePadObliv.cpad pd (InflCallC.cpad c0)) (InflCallC.rpad r0)) in *.
    (* the machine *)
    pose proof HUI as ((_ & (Bb & Bh) & _) & _).
    assert (Hbits : 0 <= is_bits s < 64) by lia.
    assert (Hhold : 0 <= is_hold s < 2 ^ 64)
      by (split; [lia | eapply Z.lt_le_trans; [exact (proj2 Bh) | apply Z.pow_le_mono_r; lia]]).
    assert (Hni : ic_next_in (cpA pd zc) = 4) by reflexivity.
    assert (Hno : ic_next_out (cpA pd zc) = 0) by reflexivity.
    assert (Hai : ic_avail_in (cpA pd zc) = NI - 4)
      by (change (ic_avail_in (cpA pd zc)) with (zlength (zc_input zc)); lia).
    assert (Hao : ic_avail_out (cpA pd zc) = NO) by (change (ic_avail_out (cpA pd zc)) with (zc_avail_out zc); lia).
    destruct (loopA_pad v ENTRYC PADC s zc pd HC) as (PI & _).
    assert (MODEL : let '(stop, w0) := inf_loop ivar_16 flush (W1A s (cpA pd zc)) in
                    stop = SLeave
                    /\ (LXA v w0 -> same_blocksA (w_s (W1A s (cpA pd zc))) (w_s w0) ->
                        lv_bndA v (w_s w0) (w_c w0) (w_r w0) /\ needvA v (w_s w0) (w_r w0) = true)).
    { rewrite EL. split; [reflexivity|]. intros HXw _. split; [exact (lv_bnd_ofA v C w' LR HXw) | exact NV]. }
    assert (PUTB : let '(stop, w0) := inf_loop ivar_16 flush (W1A s (cpA pd zc)) in ir_put (w_r w0) <= NO).
    { rewrite EL. clear - LR. unfold LRNGq in LR. cbv zeta in LR.
      destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P1 & P2 & P3 & _). lia. }
    pose proof (call_uwcA v C HPS LOOPTH HD0 ADLER CRC RNG s (cpA pd zc) R M flagp HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25
                  G10 G3 G4 HK0 HKN HKC HZA HZF Hmode Hhold Hbits Hni Hno Hai Hao HX PI KEEP HPK MODEL PUTB) as CW.
    rewrite EL in CW. cbv zeta in CW.
    destruct CW as (n0 & rt & y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y26 & y28 & y29 & y30 & y31 & M4 & MS & HM4 & HLX & HLS
                    & B & BK & GR & FKF & CKT & BK0).
    (* the leave state's fields *)
    pose proof (sL_winW (w_s w') (Infl6B.cR (w_c w') (w_r w')) (w_r w'))
      as (Fwb & Fw & Fws & Fwh & Fwn & Fbits & Fsane & Fmode).
    change (Infl6C.sL (Infl6B.sR (w_s w') (w_r w')) (Infl6B.cR (w_c w') (w_r w')) (w_r w')) with (slA w')
      in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode.
    unfold w' in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode. cbn [w_s] in Fwb, Fw, Fws, Fwh, Fwn, Fbits, Fsane, Fmode.
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & _ & _ & WI & _).
    unfold WINV in WI. destruct WI as (WL & _ & _ & Wsz).
    assert (Hws0 : is_wsize s0 = 0) by (clear - Wsz HWN; lia).
    pose proof SI as ((Wh0 & Wh1) & (Wn0 & Wn1) & _).
    pose proof SR as SRy. unfold SRNGq in SRy.
    destruct SRy as (_ & _ & _ & _ & _ & _ & _ & _ & Swbits & _).
    assert (Hsane : is_sane s0 = 1).
    { clear - SR. unfold SRNGq in SR.
      destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & _ & E & _). exact E. }
    (* the leave: below BAD, output made (leave_need with no window size) *)
    pose proof NV as NV'. unfold needvA in NV'. rewrite Hws0 in NV'. cbn [Z.eqb negb orb] in NV'.
    apply andb_prop in NV'. destruct NV' as (NV1 & _). apply andb_prop in NV1. destruct NV1 as (NV1 & NV2).
    apply Z.ltb_lt in NV2. apply Bool.negb_true_iff in NV1. apply Z.eqb_neq in NV1.
    assert (Ho : ir_out r0 <> ir_left r0) by (change (ir_out (InflCallC.rpad r0) - ir_left (InflCallC.rpad r0) <> 0) in NV1;
                                              change (ir_out (InflCallC.rpad r0)) with (ir_out r0) in NV1;
                                              change (ir_left (InflCallC.rpad r0)) with (ir_left r0) in NV1; lia).
    (* 8 <= wbits:        's askwb, or a raw stream's own wbits (LXA at the entry, kept by same_blocks) *)
    assert (W8 : 8 <= is_wbits s0).
    { unfold W1A in HX, HLS. unfold LXA in HX. cbv zeta in HX. cbn [w_s w_c w_r] in HX, HLS.
      destruct HX as (Xw & _).
      pose proof (s_entryM_fields s) as (_ & _ & _ & _ & Ewbits & _).
      assert (Ewr : is_wrap (s_entryM s) = is_wrap s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ewr in Xw.
      destruct (Z.eq_dec (is_wrap s) 0) as [Hw0|Hw0].
      - assert (Wb8 : 8 <= is_wbits (s_entryM s)) by (rewrite Hw0 in Xw; clear - Xw; lia).
        destruct HLS as (_ & _ & HB). unfold w' in HB. cbn [w_s] in HB.
        assert (E : is_wbits s0 = is_wbits (s_entryM s))
          by (apply (Z.mul_cancel_l (is_wbits s0) (is_wbits (s_entryM s)) (is_wbits (s_entryM s))); [lia | exact HB]).
        rewrite E. exact Wb8.
      - exact (InfcWb0.askwb ivar_16 flush s zc s0 c0 r0 HUI WCLs ZC ltac:(lia) Hw0 NV2 EL0 Ho). }
    (* wbits <= 15: CAR at the denied result (car_p) *)
    assert (W15 : is_wbits s0 <= 15).
    { pose proof (InflateCarInflate.car_p ivar_16 eq_refl None s zc flush CARs ZC ltac:(lia)) as CD.
      rewrite EDEN in CD. cbn [fst] in CD. destruct CD as (_ & _ & CW & _).
      assert (E : is_wbits (iset_mode (Infl6B.sR s0 r0) MEM) = is_wbits s0) by (destruct s0; reflexivity).
      rewrite E in CW. exact CW. }
    pose proof (ia_WB v C) as (_ & _ & CWB).
    assert (HWB : WB = 0) by (clear - CWB HWN; lia).
    destruct B as (Bput & _ & _ & Blo & Bn & Bout & _).
    unfold w' in Bput, Blo, Bn, Bout. cbn [w_r] in Bput, Blo, Bn, Bout.
    unfold w'.
    split; [exact EL0|]. split; [exact EL|]. split; [exact Esz|]. split; [exact EDEN|].
    split; [intros b0 g0; exact (loopW_grantA v s zc s0 c0 r0 b0 g0 Hmode EL0 LN EWR)|].
    split; [exact LR|]. split; [exact SI|]. split; [exact HLX|]. split; [exact HLS|].
    split; [rewrite Fwb; exact EWB|]. split; [exact HWB|]. split; [exact HWN|].
    split; [rewrite Fws; exact Hws0|]. split; [rewrite Fwh; clear - Wh0 Wh1 Hws0; lia|].
    split; [rewrite Fwn; clear - Wn0 Wn1 Hws0; lia|].
    split; [rewrite Fw; rewrite WL; exact HWN|]. split; [rewrite Fbits; lia|].
    split.
    { unfold InflateIeq.WDW. rewrite Fbits, Fsane, Fwh, Fwn, Fws, Fwb, Fw, EWB.
      split; [lia|]. split; [exact Hsane|]. split; [clear - Wh0 Wh1 Hws0; lia|]. split; [clear - Wn0 Wn1 Hws0; lia|].
      split; [intros X; exfalso; exact (X Hws0)|]. split; [exact Hws0 | rewrite WL; exact HWN]. }
    split; [lia|]. split; [lia|]. split; [lia|].
    exists n0, rt, y5, y6, y7, y13, y14, y15, y16, y17, y20, y22, y26, y28, y29, y30, y31, M4.
    split; [exact MS|]. split; [exact HM4|]. split; [exact BK|]. split; [exact GR|]. split; [exact FKF|].
    split; [exact CKT | exact BK0].
  Qed.
End CallWb.
End FXG.
