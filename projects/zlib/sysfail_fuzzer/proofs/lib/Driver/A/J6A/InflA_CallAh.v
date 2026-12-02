(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a InflA_En1a InflA_En5a InflA_En6a InflA_En7a InflA_CallF InflHdSA InflHdFrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflArmT6a InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Section Entry.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation S := (ca_S v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Lemma nshz_NF : Z.of_nat (nshz NF IA_NFR) = 8.
  Proof.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    unfold nshz, IA_NFR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

  Lemma hrepA6_entry : forall RNG M M1 hb g,
    hctxA v RNG hb g -> hrepA6 M (ca_hd v) hb g -> agree_out (en_F v ++ [(S + 8, 4)]) M M1 ->
    (forall x, M x <> None -> M1 x <> None) -> hrepA6 M1 (ca_hd v) hb g.
  Proof.
    intros RNG M M1 hb g HC HR AG GR.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_sp v C) as (Csp1 & _).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _ & Am_S & _).
    pose proof nshz_NF as N8.
    destruct HC as (HCf & _).
    pose proof HR as (Hh0 & Hhal & Hh80 & _ & Ham & _).
    assert (NF8 : NF mod 8 = 0) by (clear - CN3; Z.div_mod_to_equations; lia).
    assert (SEP : (ca_hd v + 80 <= NF /\ NF mod 8 = 0) \/ (NF + IA_NFR <= ca_hd v /\ ca_hd v mod 8 = 0)).
    { destruct (Z_le_gt_dec (ca_hd v + 80) NF) as [L|L]; [left; split; [exact L | exact NF8]|].
      destruct (Z_le_gt_dec (NF + IA_NFR) (ca_hd v)) as [L2|L2]; [right; split; [exact L2 | exact Hhal]|].
      exfalso. destruct (HCf (Z.max (ca_hd v) NF) ltac:(left; lia)) as (_ & N2 & _). apply N2. unfold IA_NFR in *. lia. }
    apply (hrepA6_agree _ M M1 (ca_hd v) hb g HR AG GR).
    - intros x Hin Hfp. destruct (HCf x Hfp) as (N1 & N2 & N3 & N4 & _).
      unfold en_F in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]].
      + apply N1. lia.
      + apply N2. unfold IA_NFR. lia.
      + destruct (hfpA6_amem M _ hb g x HR Hfp) as (a & n & Ha & Hx).
        apply (client_not_shadow NF IA_NFR a n x Am_N Ha ltac:(unfold IA_NFR; lia) Hx). rewrite N8. exact Hin.
      + apply N3. lia.
      + apply N4. lia.
    - intros y Hy Hin. unfold en_F in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]].
      + exact (client_not_shadow (ca_hd v) 80 FA (sp - FA) y Ham Am_F ltac:(lia) Hin Hy).
      + exact (client_not_shadow (ca_hd v) 80 NF IA_NFR y Ham Am_N ltac:(lia) ltac:(unfold IA_NFR; lia) Hy).
      + apply (shadow_rng_apart (ca_hd v) 80 NF IA_NFR y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold IA_NFR; lia)
                 SEP Hy).
        rewrite N8. exact Hin.
      + exact (client_not_shadow (ca_hd v) 80 CS IA_CSTK y Ham Am_C ltac:(lia) ltac:(lia) Hy).
      +  
        exact (client_not_shadow (ca_hd v) 80 S 7176 y Ham Am_S ltac:(lia) ltac:(lia) Hy).
    -  
      apply (obufs_shA_of _ M _ hb g HR). intros p [l|] Bo Hin; [| exact I]. cbn [obufA obuf_inA obuf_shA0] in *.
      destruct Bo as (Bp0 & _ & _ & _ & Bam & _). intros Hl y Hy Hf.
      assert (SEPB : p + zlength l <= NF \/ NF + IA_NFR <= p).
      { destruct (Z_le_gt_dec (p + zlength l) NF) as [L|L]; [left; exact L|].
        destruct (Z_le_gt_dec (NF + IA_NFR) p) as [L2|L2]; [right; exact L2|].
        exfalso. destruct (HCf (Z.max p NF) (Hin (Z.max p NF) ltac:(lia))) as (_ & N2 & _). apply N2.
        unfold IA_NFR in *. lia. }
      unfold en_F in Hf. cbn [app in_franges] in Hf.
      destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|[]]]]]].
      + exact (client_not_shadow p (zlength l) FA (sp - FA) y Bam Am_F Hl Hf Hy).
      + exact (client_not_shadow p (zlength l) NF IA_NFR y Bam Am_N Hl ltac:(unfold IA_NFR; lia) Hy).
      + rewrite <- N8 in Hf. destruct SEPB as [B1|B1].
        * exact (shadow_rng_apart p (zlength l) NF IA_NFR y ltac:(lia) ltac:(lia) Hl ltac:(unfold IA_NFR; lia)
                   (or_introl (conj B1 NF8)) Hy Hf).
        * exact (shadow_rng_apart_end NF IA_NFR p (zlength l) y ltac:(lia) ltac:(lia) ltac:(unfold IA_NFR; lia) Hl B1
                   ltac:(unfold IA_NFR; clear - NF8; Z.div_mod_to_equations; lia) Hf Hy).
      + exact (client_not_shadow p (zlength l) CS IA_CSTK y Bam Am_C Hl Hf Hy).
      + exact (client_not_shadow p (zlength l) S 7176 y Bam Am_S Hl ltac:(lia) Hy).    
  Qed.
End Entry.

Section CallAh.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPHTH : InflHdLoopATH.hloop_stmtATH HPS.    
  Hypothesis HDN : ca_hd v <> 0.    
  Variable hb : hbufsA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

   
  Definition bodyXAH (g' : gz_header) (put0 put1 : Z) (x : Z) : Prop :=
    bodyXA v put0 put1 x \/ hfpA6 (ca_hd v) hb g' x.
  Definition bodyXAH0 (g' : gz_header) (put0 put1 : Z) (x : Z) : Prop :=
    bodyXA0 v put0 put1 x \/ hfpA6 (ca_hd v) hb g' x.

  Lemma body_keepAH0 : forall (M M1 M2 : word -> option byte) (g' : gz_header) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEAH v hb g' put0 put1 M1 M2 ->
    forall x : word, ~ bodyXAH0 g' put0 put1 (bv_unsigned x) -> scr_keepA v (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 g' put0 put1 HA (_ & _ & HF) x Hx HK. unfold bodyXAH0, bodyXA0 in Hx.
    rewrite (HF x); [| intros Y; apply Hx; left; left; exact Y | intros Y; apply Hx; left; do 2 right; left; exact Y
                     | intros Y; apply Hx; left; do 4 right; left; exact Y
                     | intros Y; apply Hx; left; do 5 right; left; exact Y
                     | intros Y; apply Hx; left; do 6 right; left; exact Y
                     | intros Y; apply Hx; left; do 7 right; left; exact Y | intros Y; apply Hx; left; do 8 right; exact Y
                     | intros Y; apply Hx; right; exact Y | exact HK].
    apply HA. unfold en_F. cbn [app in_franges]. intros Y.
    destruct Y as [Y|[Y|[Y|[Y|[Y|[]]]]]]; apply Hx; left.
    - left; lia.
    - right; left; exact Y.
    - do 3 right; left; exact Y.
    - do 4 right; left; lia.
    - do 6 right; left; lia.
  Qed.

  Lemma body_keepAH : forall (M M1 M2 : word -> option byte) (g' : gz_header) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEAH v hb g' put0 put1 M1 M2 ->
    forall x : word, ~ bodyXAH g' put0 put1 (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 g' put0 put1 HA HF x Hx. apply (body_keepAH0 M M1 M2 g' put0 put1 HA HF x).
    - intros [Y|Y]; apply Hx; [left; exact (bodyXA_of0 v _ _ _ Y) | right; exact Y].
    - left. intros Y. apply Hx. left. unfold bodyXA. do 9 right. exact Y.
  Qed.

  

  Definition ckkAH (M : word -> option byte) (g : gz_header) (put0 : Z) : Prop :=
    forall (M2 : word -> option byte) (p : Z), p <= NO ->
      (forall x : word, ~ bodyXAH g put0 p (bv_unsigned x) -> M2 x = M x) ->
      (forall x, M x <> None -> M2 x <> None) -> Ck6aStmt.ck_tabs_shz0 M2.

  

  Definition hpkAH (RNG : footprint) (M : word -> option byte) (g : gz_header) (put0 : Z) : Prop :=
    forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
      agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
      MFRAMEAH v hb g put0 p M1 M2 -> HPS v RNG M2.

   
  Lemma call_loopAh : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                             (M : word -> option byte) (g : gz_header),
    IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
     
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    LXA v (W1A s c) -> pinvc NI NO WN TOT0 (W1A s c) ->
    hctxA v RNG hb g -> ZiHdKept.hfit g -> hrepA6 M (ca_hd v) hb g ->
    ckkAH M g (ir_put (w_r (W1A s c))) ->    
    hpkAH RNG M g (ir_put (w_r (W1A s c))) ->    
    let '(stop, x') := inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g) in
    exists R2 M2,
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R2 (zw (stop_pcA stop)) M2 s6a_rom)
      /\ hdl_postA v (W1A s c) hb g stop x' R2 M2
      /\ exists M1, agree_out (en_F v ++ [(S + 8, 4)]) M M1 /\ (forall x, M x <> None -> M1 x <> None)
                    /\ MFRAMEAH v hb (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) M1 M2.
  Proof.
    intros RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP
      HC HF HR CKK HPK.
    destruct (ia_entry v RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits
                Hni Hno Hai Hao)
      as (R1 & M1 & MS1 & HM1 & HR1 & C488 & C504 & AG1 & GR1).    
    assert (HE1 : ENTRYA v (W1A s c) R1 M1).
    { split; [exact HM1|]. split; [exact HX|]. split; [exact HR1|]. split; [exact C488 | exact C504]. }
    pose proof (hrepA6_entry v C RNG M M1 hb g HC HR AG1 GR1) as HRe.
     
    pose proof (LOOPHTH v RNG (W1A s c) R1 M1 hb g
                  (fun p M2 Hp HMF => CKK M2 p Hp (body_keepAH M M1 M2 g _ p AG1 HMF)
                                        (fun x Hx => proj1 (proj2 HMF) x (GR1 x Hx)))
                  (fun p M2 Hp HMF => HPK M1 M2 p Hp AG1 GR1 HMF)
                  C FP HDN HC HF HE1 HP HRe) as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & MS2 & HLP & HMF).
    exists R2, M2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact HLP|]. exists M1. split; [exact AG1|]. split; [exact GR1 | exact HMF].
  Qed.

   
  Lemma call_stopAh : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                             (M : word -> option byte) (g : gz_header),
    IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
     
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    LXA v (W1A s c) -> pinvc NI NO WN TOT0 (W1A s c) ->
    hctxA v RNG hb g -> ZiHdKept.hfit g -> hrepA6 M (ca_hd v) hb g ->
    ckkAH M g (ir_put (w_r (W1A s c))) ->    
    hpkAH RNG M g (ir_put (w_r (W1A s c))) ->    
    let '(stop, x') := inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g) in
    exists R2 M2,
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R2 (zw (stop_pcA stop)) M2 s6a_rom)
      /\ hdl_postA v (W1A s c) hb g stop x' R2 M2
      /\ (forall x : word, ~ bodyXAH (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) (bv_unsigned x) ->
                           M2 x = M x)
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ ir_put (w_r (W1A s c)) <= ir_put (w_r (fst x'))
      /\ (forall x : word, ~ bodyXAH0 (snd x') (ir_put (w_r (W1A s c))) (ir_put (w_r (fst x'))) (bv_unsigned x) ->
                           scr_keepA v (bv_unsigned x) -> M2 x = M x).
  Proof.
    intros RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hm Hhold Hbits Hni Hno Hai
      Hao HX HP HC HF HR CKK HPK.
    pose proof (call_loopAh RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4
                  (or_intror (conj HK0 (conj HKN HKC))) HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP HC HF HR CKK HPK)
      as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & MS & HLP & M1 & AG1 & GR1 & HMF).
    exists R2, M2. split; [exact MS|]. split; [exact HLP|].
    split; [exact (body_keepAH M M1 M2 _ _ _ AG1 HMF)|].
    pose proof HMF as (Hp & GR2 & _).
    split; [intros x Hx; exact (GR2 x (GR1 x Hx))|]. split; [exact Hp|].
    exact (body_keepAH0 M M1 M2 _ _ _ AG1 HMF).
  Qed.
End CallAh.
End FXG.
