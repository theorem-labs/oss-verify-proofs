(* inflate() on ASan, G6 case H-W (g-residue,           ): InflA_CallW.call_uwcA with a gz_header (ca_hd v <> 0): the
   machine run from __asan_stack_malloc_0's return to updatewindow's entry over H1's header loop
   (InflA_CallAh.call_stopAh), as             's InflA_CallGh runs the leave. The loop's machine state is the
   head-erased record whd (fst x') 0 of the header run (stop, x'); tail_uwA runs on it. The frame is bodyXAH (the final
   record's footprint added); the post adds the record: the head stays ca_hd v, hrepA6 at the final record across
   tail_uwA's change set (InflA_CallGh.hrepA6_leave), ZiHdKept.hrel from the entry's.
   rT (as InflA_CallGh rT): the loop hypothesis is InflArmT6a.hloop_stmtAT; call_stopAh's CKK is the read-through
   KEEP premise's crc tables half at g' = g.
   rH (g-residue,           ,              (c)): the loop hypothesis is InflHdLoopATH.hloop_stmtATH HPS; call_uwcAh
   takes InflA_CallAh.hpkAH (the heap fact read through) and hands it to call_stopAh. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_En1a InflA_En5a InflA_Lv5a InflA_Lv7a InflA_LvR3a InflA_LvR5a InflA_LvR7a InflA_CallB InflA_CallD InflA_CallE InflA_CallF InflA_CallG InflHdSA InflHdFrA InflA_CallAh InflA_CallGh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a InflHdLoopATH.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallWh.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPHTH : InflHdLoopATH.hloop_stmtATH HPS.   (* rH, as InflA_CallGh *)
  Hypothesis HDN : ca_hd v <> 0.   (* the record's case: H1's loop statement asks it *)
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Variable hb : hbufsA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v).
  Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** stack_malloc's return to updatewindow's entry, the header loop having left with leave_need *)
  Lemma call_uwcAh : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                            (M : word -> option byte) (flagp : Z) (g : gz_header),
    rfull R -> IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    LXA v (W1A s c) -> pinvc NI NO WN TOT0 (W1A s c) ->
    hctxA v RNG hb g -> ZiHdKept.hfit g -> hrepA6 M (ca_hd v) hb g ->
    (* read through the body's frame, the final record's footprint included (as call_finAh) *)
    (forall (M2 : word -> option byte) (g' : gz_header) (put1 : Z),
       put1 <= NO -> (forall x, hfpA6 (ca_hd v) hb g' x -> hfpA6 (ca_hd v) hb g x) ->
       (forall x : word, ~ bodyXAH v hb g' (ir_put (w_r (W1A s c))) put1 (bv_unsigned x) -> M2 x = M x) ->
       (forall x, M x <> None -> M2 x <> None) -> fkfA v M2 flagp /\ ck_tabs_shz0 M2) ->
    (* rH: the heap fact read through the entry's change and the header loop's frame *)
    hpkAH v HPS hb RNG M g (ir_put (w_r (W1A s c))) ->
    (* the model's facts at the loop's stop, on the head-erased record: it leaves, and leave_need holds *)
    (let '(stop, x') := inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g) in
     stop = SLeave
     /\ (LXA v (whd (fst x') 0) -> same_blocksA (w_s (W1A s c)) (w_s (whd (fst x') 0)) ->
         lv_bndA v (w_s (whd (fst x') 0)) (w_c (whd (fst x') 0)) (w_r (whd (fst x') 0))
         /\ needvA v (w_s (whd (fst x') 0)) (w_r (whd (fst x') 0)) = true)) ->
    (let '(stop, x') := inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g) in ir_put (w_r (fst x')) <= NO) ->
    let '(stop, x') := inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g) in
    let w' := whd (fst x') 0 in
    let r1 := w_r w' in let copy := ir_out r1 - ir_left r1 in
    (* zlib 1.4 (                 ): s4 (x20), s6 (x22) and s10 (x26) are not read after the call: free (y20 y22 y26) *)
    exists (n0 rt : Z) (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word) (M4 : word -> option byte),
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom)
        (mkst (mkR (zw lv5_RU) (zw CSP) (getr R0 3) (getr R0 4) y5 y6 y7 (zw sp) (zw FA) (zw ZP) (zw (P0 + ir_put r1))
                   (zw copy) y13 y14 y15 y16 y17 (zw ZP) (zw (ir_left r1)) y20 (zw SHB) y22 (zw (ir_ret r1))
                   (zw (shadow_of NF)) (zw NF) y26 (zw (ir_have r1)) y28 y29 y30 y31)
              (zw AddrA.f_updatewindow) M4 s6a_rom)
      /\ LMEMA v (mkW (slA w') (clA v w') (irset_ret (irset_next r1 n0) rt)) M4
      /\ LXA v w' /\ same_blocksA (w_s (W1A s c)) (w_s w') /\ lv_bndA v (w_s w') (w_c w') r1
      /\ (forall x : word, ~ bodyXAH v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put r1) (bv_unsigned x) -> M4 x = M x)
      /\ (forall x, M x <> None -> M4 x <> None)
      /\ fkfA v M4 flagp /\ ck_tabs_shz0 M4
      /\ (forall x : word, ~ bodyXAH0 v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put r1) (bv_unsigned x) ->
                           scr_keepA v (bv_unsigned x) -> M4 x = M x)
      (* the record *)
      /\ is_head (w_s (fst x')) = ca_hd v /\ hrepA6 M4 (ca_hd v) hb (snd x') /\ ZiHdKept.hrel g (snd x').
  Proof.
    intros RNG s c R M flagp g HRF FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hm Hhold
      Hbits Hni Hno Hai Hao HX HP HC HF HR KEEP HPK MODEL PUTB.
    pose proof (call_stopAh v C HPS LOOPHTH HDN hb RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC
                  HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP HC HF HR
                  (fun M2 p Hp HK HG => proj2 (KEEP M2 g p Hp (fun x H => H) HK HG)) HPK) as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct MODEL as (-> & MODEL).
    destruct L as (R2 & M2 & MS2 & (HLP & HHD & HRP & HREL) & BK & GR2 & Hput & BK0).
    pose proof HLP as (_ & HLX & HLS & HLR).
    pose proof (hfpA6_hrel M2 (ca_hd v) hb g (snd x') HREL HRP) as SUBX.
    destruct (KEEP M2 (snd x') (ir_put (w_r (fst x'))) PUTB SUBX BK GR2) as (FKF2 & CKT2).
    destruct x' as [w1 g'']. cbn [fst snd] in *.
    destruct (MODEL HLX HLS) as (B & NV).
    destruct (tail_uwA v C ADLER CRC RNG (W1A s c) (iset_head (w_s w1) 0) (w_c w1) (w_r w1) R2 M2 FP HLP CKT2 B NV)
      as (R3 & M4 & n0 & rt & MS3 & HM4 & AG4 & GR4 & U1 & U2 & U10 & U11 & U12 & U8 & U9 & U18 & U19 & U24 & U25
          & U27 & U21 & U23 & U3 & U4).
    pose proof (hrepA6_leave v C hb RNG M2 M4 g g'' _ HC HREL HRP AG4 GR4 (leave_F1 v C hb RNG g HC)) as HR4.
    pose proof (msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ (mstepsF_trans _ _ _ _ _ MS2 MS3)) HRF)
      as HR3. cbn [ms_regs mkst] in HR3.
    destruct HR3 as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                     & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ER3).
    subst R3.
    destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                y24 y25 y26 y27 y28 y29 y30 y31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
          & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    rewrite g1 in U1. rewrite g2 in U2. rewrite g10 in U10. rewrite g11 in U11. rewrite g12 in U12.
    rewrite g8 in U8. rewrite g9 in U9. rewrite g18 in U18. rewrite g19 in U19.
    rewrite g21 in U21. rewrite g23 in U23. rewrite g24 in U24. rewrite g25 in U25.
    rewrite g27 in U27. rewrite g3 in U3. rewrite g4 in U4.
    subst y1 y2 y3 y4 y10 y11 y12 y8 y9 y18 y19 y21 y23 y24 y25 y27.
    (* the leave's and updatewindow's change sets lie inside the body's *)
    assert (SUBL : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                   bodyXAH v hb g'' (ir_put (w_r (W1A s c))) (ir_put (w_r w1)) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXAH. left. unfold bodyXA.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (SUBL0 : forall x, in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x ->
                    bodyXAH0 v hb g'' (ir_put (w_r (W1A s c))) (ir_put (w_r w1)) x).
    { intros x Hx. unfold stk_out in Hx. cbn [app in_franges] in Hx. unfold bodyXAH0. left. unfold bodyXA0.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      - do 4 right; left; lia.
      - do 5 right; left; exact Hx.
      - do 7 right; left; lia.
      - do 6 right; left; lia. }
    assert (BK4 : forall x : word, ~ bodyXAH v hb g'' (ir_put (w_r (W1A s c))) (ir_put (w_r w1)) (bv_unsigned x) ->
                    M4 x = M x).
    { intros x Hx. rewrite (AG4 x); [exact (BK x Hx)|]. intros Hin. exact (Hx (SUBL _ Hin)). }
    assert (GR24 : forall x, M x <> None -> M4 x <> None) by (intros x Hx; exact (GR4 x (GR2 x Hx))).
    destruct (KEEP M4 g'' (ir_put (w_r w1)) PUTB SUBX BK4 GR24) as (FKF4 & CKT4).
    exists n0, rt, y5, y6, y7, y13, y14, y15, y16, y17, y20, y22, y26, y28, y29, y30, y31, M4.
    split; [exact (mstepsF_trans _ _ _ _ _ MS2 MS3)|].
    split; [exact HM4|].
    split; [exact HLX|]. split; [exact HLS|]. split; [exact B|].
    split; [exact BK4|]. split; [exact GR24|]. split; [exact FKF4|]. split; [exact CKT4|].
    split; [intros x Hx HK; rewrite (AG4 x); [exact (BK0 x Hx HK)|]; intros Hin; exact (Hx (SUBL0 _ Hin))|].
    split; [exact HHD|]. split; [exact HR4 | exact HREL].
  Qed.
End CallWh.
End FXG.
