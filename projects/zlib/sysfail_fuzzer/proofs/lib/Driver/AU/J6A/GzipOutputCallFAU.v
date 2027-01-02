(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateSource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputEn6aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputEn7aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCallAAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTablesAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section CallF.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : GzipOutputTableInputAU.native_loop HPS.    
  Hypothesis HD0 : ca_hd v = 0.    
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

   
  Definition bodyXA (put0 put1 : Z) (x : Z) : Prop :=
    (FA <= x < sp) \/ (NF <= x < NF + 24) \/ (NF + 32 <= x < NF + 36) \/ (shadow_of NF <= x < shadow_of NF + 8)
    \/ (CS <= x < CSP) \/ (shadow_of CS <= x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
    \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112) \/ (P0 + put0 <= x < P0 + put1) \/ in_franges (ca_SCR v) x.

  

  Definition bodyXA0 (put0 put1 : Z) (x : Z) : Prop :=
    (FA <= x < sp) \/ (NF <= x < NF + 24) \/ (NF + 32 <= x < NF + 36) \/ (shadow_of NF <= x < shadow_of NF + 8)
    \/ (CS <= x < CSP) \/ (shadow_of CS <= x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
    \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112) \/ (P0 + put0 <= x < P0 + put1).

  Lemma bodyXA_of0 : forall put0 put1 x, bodyXA0 put0 put1 x -> bodyXA put0 put1 x.
  Proof.
    unfold bodyXA0, bodyXA. intros put0 put1 x H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];
      [left | right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left
      | do 6 right; left | do 7 right; left | do 8 right; left]; exact H.
  Qed.

  Lemma body_keepA0 : forall (M M1 M2 : word -> option byte) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEA v put0 put1 M1 M2 ->
    forall x : word, ~ bodyXA0 put0 put1 (bv_unsigned x) -> scr_keepA v (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 put0 put1 HA (_ & _ & HF) x Hx HK. unfold bodyXA0 in Hx.
    rewrite (HF x); [| intros H; apply Hx; left; exact H | intros H; apply Hx; do 2 right; left; exact H
                     | intros H; apply Hx; do 4 right; left; exact H | intros H; apply Hx; do 5 right; left; exact H
                     | intros H; apply Hx; do 6 right; left; exact H | intros H; apply Hx; do 7 right; left; exact H
                     | intros H; apply Hx; do 8 right; exact H | exact HK].
    apply HA. unfold en_F. cbn [app in_franges]. intros H.
    destruct H as [H|[H|[H|[H|[H|[]]]]]]; apply Hx.
    - left; lia.
    - right; left; exact H.
    - do 3 right; left; exact H.
    - do 4 right; left; lia.
    - do 6 right; left; lia.
  Qed.

  Lemma body_keepA : forall (M M1 M2 : word -> option byte) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEA v put0 put1 M1 M2 ->
    forall x : word, ~ bodyXA put0 put1 (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 put0 put1 HA HF x Hx. apply (body_keepA0 M M1 M2 put0 put1 HA HF x).
    - intros H. exact (Hx (bodyXA_of0 _ _ _ H)).
    - left. intros H. apply Hx. unfold bodyXA. do 9 right. exact H.
  Qed.

  

  Definition ckkA (M : word -> option byte) (put0 : Z) : Prop :=
    forall (M2 : word -> option byte) (p : Z), p <= NO ->
      (forall x : word, ~ bodyXA put0 p (bv_unsigned x) -> M2 x = M x) ->
      (forall x, M x <> None -> M2 x <> None) -> Ck6aStmt.ck_tabs_shz0 M2.

  

  Definition hpkA (RNG : footprint) (M : word -> option byte) (put0 : Z) : Prop :=
    forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
      agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
      MFRAMEA v put0 p M1 M2 -> HPS v RNG M2.

   
  Lemma call_stopA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (R : bvmap 5 word)
                            (M : word -> option byte),
    GzipInflateSource.view (W1A s c) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF + 8 -> M x <> None) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LXA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) ->
    ckkA M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) ->    
    hpkA RNG M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) ->    
    let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) in
    exists R2 M2,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.stop_pcA stop)) M2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.loop_postA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c) stop w' R2 M2
      /\ (forall x : word, ~ bodyXA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) (bv_unsigned x) -> M2 x = M x)
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')
       
      /\ (forall x : word, ~ bodyXA0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.W1A s c))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) (bv_unsigned x) ->
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.scr_keepA v (bv_unsigned x) -> M2 x = M x).
  Proof.
    intros RNG s c R M input FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hm Hhold Hbits Hni Hno Hai Hao
      HX HP CKK HPK.
    pose proof (call_loopA v C HPS LOOPTH HD0 RNG s c R M input FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4
                  (or_intror (conj HK0 (conj HKN HKC))) HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP
                  (fun M1 M2 p Hp AG GR HMF => CKK M2 p Hp (body_keepA M M1 M2 _ p AG HMF)
                                                 (fun x Hx => proj1 (proj2 HMF) x (GR x Hx))) HPK) as L.
    destruct (inf_loop ivar_16 flush (W1A s c)) as [stop w'].
    destruct L as (R2 & M2 & MS & HLP & M1 & AG1 & GR1 & HMF).
    exists R2, M2. split; [exact MS|]. split; [exact HLP|].
    split; [exact (body_keepA M M1 M2 _ _ AG1 HMF)|].
    pose proof HMF as (Hp & GR2 & _).
    split; [intros x Hx; exact (GR2 x (GR1 x Hx))|]. split; [exact Hp|].
    exact (body_keepA0 M M1 M2 _ _ AG1 HMF).
  Qed.
End CallF.
End FXG.
