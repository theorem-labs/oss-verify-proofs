(*                    driver world: the loop without HNE-2 A7's NU premise (InflLoopTH6a),           *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 shared top (g-residue,           ): the loop's run from __asan_stack_malloc_0's return with
   ONE frame fact for the whole body: call_stopA is InflA_CallA.call_loopA with the entry's change (en_F, the mode
   word) and the arms' MFRAMEA folded into bodyXA, the set of addresses the body may change. What the top reads after
   the loop through that fact: the hbuf frame's flag-pointer word (NF + 56, when the scratch ranges leave it out), the
   crc tables' shadow (ck_tabs_shz0), and the client frame rule.
   r4 (KEEP,          ): call_stopA's post also keeps InflCtx6a r9's scr_keepA bytes outside bodyXA0 (bodyXA without
   the scratch ranges): the live blocks, their fake frames' shadow and the fake stack's fixed bytes.
   rT (            ,           ,                  (1); g-residue's item 4): the loop is InflArmT6a.loop_stmtAT.
   call_stopA takes ckkA M put0 (the tables' zero shadow in every memory that differs from M only inside bodyXA, with
   put <= NO: the form ENT's KEEP clause gives) and hands call_loopA its premise through body_keepA.
   rH (g-residue,           ,              (c)): the loop is InflLoopTH6a.loop_stmtATH HPS; call_stopA takes hpkA M put0
   (the heap fact in every memory reached from M by the entry's change and a loop frame, call_loopA's HPK form). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflA_En1a InflA_En5a InflA_En6a InflA_En7a InflA_CallA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a InflLoopTH6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallF.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : InflLoopTH6a.loop_stmtATH HPS.   (* rH + HNE-2 A7: the loop with NU at its entry *)
  Hypothesis HD0 : ca_hd v = 0.   (* InflCtx6a r10: no gz_header, as the loop statement asks *)
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** what the body (the entry's walks and the arms) may change *)
  Definition bodyXA (put0 put1 : Z) (x : Z) : Prop :=
    (FA <= x < sp) \/ (NF <= x < NF + 24) \/ (NF + 32 <= x < NF + 36) \/ (shadow_of NF <= x < shadow_of NF + 8)
    \/ (CS <= x < CSP) \/ (shadow_of CS <= x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
    \/ (S <= x < S + 7176) \/ (ZP <= x < ZP + 112) \/ (P0 + put0 <= x < P0 + put1) \/ in_franges (ca_SCR v) x.

  (** r4 (KEEP,          ): bodyXA without the scratch ranges; the body keeps every byte outside it that MFRAMEA's
      scr_keepA keeps (the live blocks, their fake frames' shadow, the fake stack's fixed bytes) *)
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

  (** rT: the crc tables' zero shadow in every memory the body may reach from M with the output's put within NO (the
      form ENT's KEEP clause gives) *)
  Definition ckkA (M : word -> option byte) (put0 : Z) : Prop :=
    forall (M2 : word -> option byte) (p : Z), p <= NO ->
      (forall x : word, ~ bodyXA put0 p (bv_unsigned x) -> M2 x = M x) ->
      (forall x, M x <> None -> M2 x <> None) -> Ck6aStmt.ck_tabs_shz0 M2.

  (** rH: the heap fact in every memory reached from M by the entry's change and then a loop frame with put <= NO
      (call_loopA's HPK) *)
  Definition hpkA (RNG : footprint) (M : word -> option byte) (put0 : Z) : Prop :=
    forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
      agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
      MFRAMEA v put0 p M1 M2 -> HPS v RNG M2.

  (** stack_malloc's return to the loop's stop, with the body's frame fact *)
  Lemma call_stopA : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                            (M : word -> option byte),
    IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    LXA v (W1A s c) -> pinvc NI NO WN TOT0 (W1A s c) ->
    ckkA M (ir_put (w_r (W1A s c))) ->   (* rT *)
    hpkA RNG M (ir_put (w_r (W1A s c))) ->   (* rH *)
    let '(stop, w') := inf_loop ivar_16 flush (W1A s c) in
    exists R2 M2,
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R2 (zw (stop_pcA stop)) M2 s6a_rom)
      /\ loop_postA v (W1A s c) stop w' R2 M2
      /\ (forall x : word, ~ bodyXA (ir_put (w_r (W1A s c))) (ir_put (w_r w')) (bv_unsigned x) -> M2 x = M x)
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ ir_put (w_r (W1A s c)) <= ir_put (w_r w')
      (* r4 (KEEP): and scr_keepA's bytes outside bodyXA0 *)
      /\ (forall x : word, ~ bodyXA0 (ir_put (w_r (W1A s c))) (ir_put (w_r w')) (bv_unsigned x) ->
                           scr_keepA v (bv_unsigned x) -> M2 x = M x).
  Proof.
    intros RNG s c R M FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hm Hhold Hbits Hni Hno Hai Hao
      HX HP CKK HPK.
    pose proof (call_loopA v C HPS LOOPTH HD0 RNG s c R M FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4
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
