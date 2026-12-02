(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; SAX_LEN destructs the 1.4
   fast-path test (bits < 8 added).  Edit marked [14]. *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2StallD — IH3, the precise stall, sweep 1: the decoding arms (pc-inflate,           , DRAFT r1).
    A DECODE1 leave is a first-level stall; a DECODE2 leave is a second-level stall, read again at the leave hold
    (the first-level entry is the same there: it links, so its bits are the table root, which the hold keeps).
    The table facts are read at the LEAVE state: the postcondition here takes [sinv] of the leave state as a premise
    ([SLX]); the existing invariant gives [sinv] at every leave (InflateInvKit.apost), so the dispatch level discharges
    it there. Hence the arms here need no table precondition, and the arms that build tables (CODELENS, LENLENS)
    chain into the decoding arms with the mode alone. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallT.
Local Open Scope Z_scope.

(** ** Small facts *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma code_bits_le : forall e, code_bits e <= 255.
Proof.
  intros e. unfold code_bits. replace 255 with (Z.ones 8) at 1 by reflexivity. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Z.shiftr e 8) (2 ^ 8) ltac:(lia)). cbn in *. lia.
Qed.

Lemma code_bits_ge : forall e, 0 <= code_bits e.
Proof.
  intros e. unfold code_bits. replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma code_bits_le1000 : forall e, code_bits e <= 1000.
Proof. intros e. pose proof (code_bits_le e). lia. Qed.

Lemma wrap32_sum_le : forall a b, 0 <= a <= 255 -> 0 <= b <= 255 -> wrap32 (a + b) <= 1000.
Proof. intros a b Ha Hb. rewrite wrap32_id by lia. lia. Qed.

(** A DECODE with fuel [S k] that returns, from any held count: the first pull wraps the count into [0, 2^32), so
    an exhausted run holds at least [8 k] bits. *)
Lemma DECODE_k_run1 : forall k p index need w here w1, DECODE_k (S k) p index need w = ARun here w1 ->
  (forall e, need e <= 1000) ->
  w_s w1 = w_s w /\ here = code_at (w_s w) p (index (ir_hold (w_r w1)))
  /\ (need here <= ir_bits (w_r w1) \/ 8 * Z.of_nat k <= ir_bits (w_r w1)).
Proof.
  intros k p index need w here w1 E Hneed. cbn [DECODE_k] in E.
  unfold abind, HOLD, gr, gs in E. cbv beta iota in E.
  destruct (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) eqn:B.
  - unfold aret in E. injection E as <- <-. apply Z.leb_le in B.
    split; [reflexivity|]. split; [reflexivity|]. left. exact B.
  - unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
    set (w2 := wset_r w _) in E.
    assert (B2 : 0 <= ir_bits (w_r w2)) by (subst w2; exact (proj1 (wrap32_range _))).
    destruct (DECODE_k_run k p index need w2 here w1 E Hneed B2) as (S1 & H1 & D1).
    assert (S2 : w_s w2 = w_s w) by (subst w2; reflexivity).
    rewrite S2 in S1, H1. split; [exact S1|]. split; [exact H1|].
    destruct D1 as [D1|D1]; [left; exact D1 | right; lia].
Qed.

(** ** The leave-state form of the sweep *)

Definition SLX (fl : Z) (w : iw) : Prop := sinv (w_s w) -> SL fl w.
Definition spostX {A} (fl : Z) (a : ares A) : Prop := match a with ALeave w' => SLX fl w' | _ => True end.
Definition SAX {A} (fl : Z) (P : iw -> Prop) (m : AM A) : Prop := forall w, P w -> spostX fl (m w).
Definition SAsX {A} (fl : Z) (Ps : inflate_state -> Prop) (m : AM A) : Prop := SAX fl (fun w => Ps (w_s w)) m.

Section XRules.
Context {A B : Type}.
Variable fl : Z.

Lemma SAX_of_SA : forall P (m : AM A), SA fl P m -> SAX fl P m.
Proof.
  intros P m H w Hw. specialize (H w Hw). destruct (m w) as [a w'|w'|rc w']; cbn in *; [exact I | | exact I].
  intros _. exact H.
Qed.

Lemma SAsX_of_SAs : forall Ps (m : AM A), SAs fl Ps m -> SAsX fl Ps m.
Proof. intros Ps m H. exact (SAX_of_SA _ m H). Qed.

Lemma SAX_weaken : forall (P P' : iw -> Prop) (m : AM A), (forall w, P w -> P' w) -> SAX fl P' m -> SAX fl P m.
Proof. intros P P' m H Hm w Hw. exact (Hm w (H w Hw)). Qed.

Lemma SAX_bind : forall (P : iw -> Prop) (Q : A -> iw -> Prop) (m : AM A) (f : A -> AM B),
  (forall w, P w -> spostX fl (m w) /\ forall a w', m w = ARun a w' -> Q a w') ->
  (forall a, SAX fl (Q a) (f a)) -> SAX fl P (abind m f).
Proof.
  intros P Q m f H Hf w Hw. unfold abind. destruct (H w Hw) as [H1 H2].
  destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn in *; auto. exact (Hf a w' (H2 a w' eq_refl)).
Qed.

Lemma SAX_gs_then_w : forall (P : iw -> Prop) (g : inflate_state -> A) (f : A -> AM B),
  (forall a, SAX fl (fun w => P w /\ g (w_s w) = a) (f a)) -> SAX fl P (abind (gs g) f).
Proof. intros P g f H w Hw. unfold abind, gs. cbv beta iota. apply (H (g (w_s w))). split; [exact Hw | reflexivity]. Qed.

Lemma SAsX_gs_then : forall Ps (g : inflate_state -> A) (f : A -> AM B),
  (forall a, SAsX fl (fun s => Ps s /\ g s = a) (f a)) -> SAsX fl Ps (abind (gs g) f).
Proof. intros Ps g f H w Hw. unfold abind, gs. cbv beta iota. apply (H (g (w_s w))). split; [exact Hw | reflexivity]. Qed.

Lemma SAsX_gr_then : forall Ps (g : iregs -> A) (f : A -> AM B),
  (forall a, SAsX fl Ps (f a)) -> SAsX fl Ps (abind (gr g) f).
Proof. intros Ps g f H w Hw. unfold abind, gr. cbv beta iota. exact (H _ w Hw). Qed.

Lemma SAsX_nl_then : forall Ps (m : AM A) (f : A -> AM B), NL m ->
  (forall a, SAsX fl (fun _ => True) (f a)) -> SAsX fl Ps (abind m f).
Proof.
  intros Ps m f Hn Hf w Hw. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn.
  - exact (Hf a w' I).
  - exfalso. exact (Hn w w' E).
  - exact I.
Qed.

Lemma SAsX_pure_then : forall (M : Z) (m : AM A) (f : A -> AM B), NL m -> KM m ->
  (forall a, SAsX fl (fun s => is_mode s = M) (f a)) -> SAsX fl (fun s => is_mode s = M) (abind m f).
Proof.
  intros M m f Hn Hk Hf w Hw. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; cbn.
  - apply Hf. rewrite (Hk w a w' E). exact Hw.
  - exfalso. exact (Hn w w' E).
  - exact I.
Qed.

Lemma SAsX_bind_any : forall Ps (m : AM A) (f : A -> AM B),
  SAs fl Ps m -> (forall a, SAsX fl (fun _ => True) (f a)) -> SAsX fl Ps (abind m f).
Proof.
  intros Ps m f Hm Hf w Hw. specialize (Hm w Hw). unfold abind.
  destruct (m w) as [a w'|w'|rc w']; cbn in *; [exact (Hf a w' I) | intros _; exact Hm | exact I].
Qed.
End XRules.

Lemma SAsX_set_mode_then : forall fl {B} Ps (M' : Z) (k : AM B),
  SAsX fl (fun s => is_mode s = M') k -> SAsX fl Ps (set_mode M' ;; k)%am.
Proof.
  intros fl B Ps M' k Hk w Hw. unfold abind, set_mode, us. cbv beta iota. apply Hk. cbn. reflexivity.
Qed.

(** ** The two-level decode, generic in the table (LEN / DIST) *)

Section Decode.
Variable iv : ivariant.
Variable fl : Z.

Lemma SAX_decode : forall (M : Z) (pc : inflate_state -> codeptr) (rt : inflate_state -> Z) (lk : Z -> bool)
  (cond : Z -> bool) (tail : Z -> AM unit),
  (forall e, cond e = lk (code_op e)) ->
  (forall s h b, is_mode s = M -> dstall s (pc s) (rt s) lk h b -> SCN s h b) ->
  (forall s h, is_mode s = M -> sinv s -> lk (code_op (code_at s (pc s) (BITSv h (rt s)))) = true ->
     code_bits (code_at s (pc s) (BITSv h (rt s))) = rt s /\ 1 <= rt s <= 15) ->
  (forall e, SAsX fl (fun _ => True) (tail e)) ->
  SAsX fl (fun s => is_mode s = M)
    (do s <- gs (fun s => s) ;
     do here <- DECODE1 (pc s) (rt s) ;
     do here <- (if cond here then
                   let last := here in
                   do here <- DECODE2 (pc s) last ;
                   DROPBITS (code_bits last) ;;
                   add_back iv (code_bits last) ;;
                   aret here
                 else aret here) ;
     tail here)%am.
Proof.
  intros M pc rt lk cond tail Hc Hscn Hroot Htail.
  apply SAX_gs_then_w. intros a.
  set (Q1 := fun (e1 : Z) (w1 : iw) =>
    w_s w1 = a /\ is_mode a = M
    /\ e1 = code_at a (pc a) (BITSv (ir_hold (w_r w1)) (rt a))
    /\ (code_bits e1 <= ir_bits (w_r w1) \/ 56 <= ir_bits (w_r w1))).
  apply (SAX_bind fl _ Q1).
  - intros w [Hm Ha]. subst a. split.
    + destruct (DECODE1 (pc (w_s w)) (rt (w_s w)) w) as [e1 w1|w1|rc w1] eqn:D; cbn [spostX]; [exact I| |exact I].
      unfold DECODE1 in D. destruct (DECODE_k_leave _ _ _ _ _ _ D) as (S1 & _ & _ & B1 & _ & _).
      intros _ _ _ _ _ _. rewrite S1. apply Hscn; [exact Hm|]. unfold dstall. left. rewrite S1 in B1. exact B1.
    + intros e1 w1 D. unfold DECODE1 in D.
      destruct (DECODE_k_run1 _ _ _ _ _ _ _ D code_bits_le1000) as (S1 & E1 & C1).
      unfold Q1. split; [exact S1|]. split; [exact Hm|]. split; [exact E1|].
      destruct C1 as [C1|C1]; [left; exact C1 | right; cbn in C1; lia].
  - intros e1. rewrite (Hc e1). destruct (lk (code_op e1)) eqn:LK.
    + apply (SAX_bind fl _ (fun _ _ => True)).
      * intros w1 (S1 & Hm & E1 & C1). split; [| intros; exact I].
        unfold abind at 1. destruct (DECODE2 (pc a) e1 w1) as [e2 w2|w2|rc w2] eqn:D2.
        -- cbn. unfold abind, DROPBITS, add_back, aux, ur, us, aret. destruct (iv_aux iv); cbn; exact I.
        -- cbn [spostX]. unfold DECODE2 in D2.
           destruct (DECODE_k_leave _ _ _ _ _ _ D2) as (S2 & _ & _ & B2 & _ & _).
           intros Hsv _ _ _ _ _. rewrite S2, S1 in Hsv.
           assert (Hl : lk (code_op (code_at a (pc a) (BITSv (ir_hold (w_r w1)) (rt a)))) = true)
             by (rewrite <- E1; exact LK).
           destruct (Hroot a (ir_hold (w_r w1)) Hm Hsv Hl) as [Hr1 Hr2].
           rewrite <- E1 in Hr1.
           assert (Hn : 0 <= rt a <= ir_bits (w_r w1)) by (destruct C1 as [C1|C1]; lia).
           destruct (DECODE_k_leave_hold _ _ _ _ _ _ (rt a) D2
                       (fun e => wrap32_sum_le _ _ (conj (code_bits_ge e1) (code_bits_le e1))
                                   (conj (code_bits_ge e) (code_bits_le e))) Hn ltac:(lia)) as (Hh & Hbb).
           rewrite S2, S1. apply Hscn; [exact Hm|]. unfold dstall. right.
           assert (Ee : code_at a (pc a) (BITSv (ir_hold (w_r w2)) (rt a)) = e1)
             by (rewrite Hh; symmetry; exact E1).
           rewrite Ee. split; [exact LK|]. split; [lia|]. rewrite S2, S1 in B2. exact B2.
        -- cbn. exact I.
      * intros e2. exact (Htail e2).
    + apply (SAX_weaken fl _ (fun _ => True)); [intros; exact I|]. exact (Htail e1).
Qed.
End Decode.

(** ** The arms *)

Section Arms.
Variable iv : ivariant.
Variable fl : Z.

Lemma SAX_DIST : SAsX fl (fun s => is_mode s = DIST) (arm_DIST iv).
Proof.
  pose proof (SA_DISTEXT iv fl) as HX.
  unfold arm_DIST. apply (SAX_decode iv fl DIST (fun s => is_distcode s) (fun s => is_distbits s) lk_dist
                            (fun here => Z.land (code_op here) 240 =? 0)).
  - intros e. reflexivity.
  - intros s h b Hm D. unfold SCN. rewrite Hm.
    cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
      TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT Z.eqb Pos.eqb orb]. exact D.
  - intros s h Hm Hs Hl. unfold sinv in Hs. cbv zeta in Hs. destruct Hs as (_ & _ & _ & HT & _).
    exact (link_root_dist s h (HT ltac:(rewrite Hm; reflexivity)) Hl).
  - intros e. apply SAsX_of_SAs. sa.
Qed.

Lemma SAX_LENEXT : SAsX fl (fun s => is_mode s = LENEXT) (arm_LENEXT iv).
Proof.
  pose proof SAX_DIST as HD.
  unfold arm_LENEXT. apply SAsX_gs_then. intros a.
  apply SAsX_bind_any.
  - sa.
  - intros _. apply SAsX_nl_then; [nl_prim | intros _]. apply SAsX_set_mode_then. exact HD.
Qed.

Lemma SAX_LEN : SAsX fl (fun s => is_mode s = LEN) (arm_LEN iv).
Proof.
  pose proof SAX_LENEXT as HX.
  unfold arm_LEN. apply SAsX_gr_then. intros r.
  (* [14] zlib 1.4 LEN: the fast path also needs bits < 8 *)
  destruct (iv_fast iv && (6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)) eqn:F.
  - apply SAsX_of_SAs. sa.
  - apply SAsX_pure_then; [nl_prim | apply KM_aux; intros s; reflexivity | intros _].
    apply (SAX_decode iv fl LEN (fun s => is_lencode s) (fun s => is_lenbits s) lk_len
             (fun here => negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0))).
    + intros e. reflexivity.
    + intros s h b Hm D. unfold SCN. rewrite Hm.
      cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_
        COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT Z.eqb Pos.eqb orb]. exact D.
    + intros s h Hm Hs Hl. unfold sinv in Hs. cbv zeta in Hs. destruct Hs as (_ & _ & _ & HT & _).
      exact (link_root_len s h (HT ltac:(rewrite Hm; reflexivity)) Hl).
    + intros e.
      apply SAsX_nl_then; [nl_prim | intros _].
      apply SAsX_nl_then; [nl_prim | intros _].
      apply SAsX_nl_then; [nl_prim | intros _].
      destruct (code_op e =? 0); [apply SAsX_of_SAs; sa|].
      destruct (negb (Z.land (code_op e) 32 =? 0)); [apply SAsX_of_SAs; sa|].
      destruct (negb (Z.land (code_op e) 64 =? 0)); [apply SAsX_of_SAs; sa|].
      apply SAsX_nl_then; [nl_prim | intros _]. apply SAsX_set_mode_then. exact HX.
Qed.

Lemma SAX_LEN_ : SAsX fl (fun s => is_mode s = LEN_) (arm_LEN_ iv).
Proof. pose proof SAX_LEN as HL. unfold arm_LEN_. apply SAsX_set_mode_then. exact HL. Qed.

End Arms.

(** ** The code-lengths table (CODELENS): a re-read at the leave hold finds the same entry, by the table's
    replication ([ctab_rep]) when the entry is shorter than the root *)

Lemma NEEDBITS_k_leave_hold : forall k n w w' m, NEEDBITS_k k n w = ALeave w' -> n <= 1000 ->
  0 <= m <= ir_bits (w_r w) -> m <= 32 ->
  BITSv (ir_hold (w_r w')) m = BITSv (ir_hold (w_r w)) m /\ ir_bits (w_r w) <= ir_bits (w_r w').
Proof.
  induction k as [|k IH]; intros n w w' m E Hn Hm H32; cbn [NEEDBITS_k] in E.
  - unfold aret in E. discriminate E.
  - unfold abind, gr in E. cbv beta iota in E. destruct (ir_bits (w_r w) <? n) eqn:B.
    + apply Z.ltb_lt in B. unfold abind, PULLBYTE in E. destruct (ir_have (w_r w) =? 0).
      * injection E as <-. split; [reflexivity | lia].
      * set (w1 := wset_r w _) in E.
        assert (B1 : ir_bits (w_r w1) = ir_bits (w_r w) + 8) by (subst w1; cbn; apply wrap32_id; lia).
        destruct (IH n w1 w' m E Hn ltac:(lia) H32) as (E1 & L1).
        split; [| lia]. rewrite E1. subst w1. cbn. apply BITSv_pull; lia.
    + unfold aret in E. discriminate E.
Qed.

Lemma ctab_facts : forall s, ctab_ok s = true ->
  is_lencode s = CDyn 0 /\ tab_ok CODES (cat (is_codes s) (CDyn 0)) (is_lenbits s) (is_next s) = true.
Proof.
  intros s C. unfold ctab_ok, ctab_okf in C.
  destruct (is_lencode s) as [o| |]; try discriminate C.
  destruct o as [|p|p]; try discriminate C.
  apply andb_prop in C. destruct C as [C _]. split; [reflexivity | exact C].
Qed.

Lemma ctab_reread : forall s h1 h' bw, ctab_ok s = true -> ctab_rep s ->
  (forall n, 0 <= n <= bw -> n <= 32 -> BITSv h' n = BITSv h1 n) ->
  code_bits (code_at s (is_lencode s) (BITSv h1 (is_lenbits s))) <= bw ->
  code_at s (is_lencode s) (BITSv h' (is_lenbits s)) = code_at s (is_lencode s) (BITSv h1 (is_lenbits s)).
Proof.
  intros s h1 h' bw CT CR HH CB.
  destruct (ctab_facts s CT) as [LC T]. unfold ctab_rep in CR. rewrite LC in CR, CB |- *.
  rewrite !code_at_cat. rewrite code_at_cat in CB.
  set (rd := cat (is_codes s) (CDyn 0)) in *. set (lb := is_lenbits s) in *.
  destruct (InflateInv.tab_ok_root _ _ _ _ T) as (R1 & _ & _).
  pose proof (BITSv_root h1 lb ltac:(lia)) as X1. pose proof (BITSv_root h' lb ltac:(lia)) as X2.
  destruct (tab_root_entry CODES rd lb _ (BITSv h1 lb) T X1) as (Bc & _ & _ & K).
  destruct (Z_le_gt_dec lb bw) as [L|L].
  - rewrite (HH lb ltac:(lia) ltac:(lia)). reflexivity.
  - assert (NK : is_linkop (code_op (rd (BITSv h1 lb))) = false).
    { destruct K as [[K _]|(_ & K & _)]; [exact K | lia]. }
    set (cb := code_bits (rd (BITSv h1 lb))) in *.
    assert (D : (2 ^ cb | 2 ^ lb)) by (exists (2 ^ (lb - cb)); rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (EQ : BITSv h1 lb mod 2 ^ cb = BITSv h' lb mod 2 ^ cb).
    { rewrite (BITSv_mod h1 lb), (BITSv_mod h' lb) by lia.
      rewrite (Z.mod_mod_divide _ _ _ D), (Z.mod_mod_divide _ _ _ D).
      rewrite <- (BITSv_mod h1 cb), <- (BITSv_mod h' cb) by lia. symmetry. apply HH; lia. }
    destruct CR as [CR _]. exact (CR (BITSv h1 lb) (BITSv h' lb) X1 X2 NK EQ).
Qed.

Lemma ctab_bits : forall s h, ctab_ok s = true -> code_bits (code_at s (is_lencode s) (BITSv h (is_lenbits s))) <= 15.
Proof.
  intros s h CT. destruct (ctab_facts s CT) as [LC T]. rewrite LC, code_at_cat.
  destruct (InflateInv.tab_ok_root _ _ _ _ T) as (R1 & _ & _).
  destruct (tab_root_entry CODES _ _ _ (BITSv h (is_lenbits s)) T (BITSv_root h (is_lenbits s) ltac:(lia))) as (Bc & _). lia.
Qed.

(** ** A Hoare form with the leave-state postcondition, for the code-lengths loop body *)

Definition hpostX {A} (fl : Z) (Q : A -> iw -> Prop) (a : ares A) : Prop :=
  match a with ARun x w' => Q x w' | ALeave w' => SLX fl w' | ARet _ _ => True end.
Definition HX {A} (fl : Z) (P : iw -> Prop) (m : AM A) (Q : A -> iw -> Prop) : Prop := forall w, P w -> hpostX fl Q (m w).

Section HRules.
Context {A B : Type}.
Variable fl : Z.

Lemma HX_bind : forall P (m : AM A) Q (f : A -> AM B) R,
  HX fl P m Q -> (forall a, HX fl (Q a) (f a) R) -> HX fl P (abind m f) R.
Proof.
  intros P m Q f R Hm Hf w Hw. specialize (Hm w Hw). unfold abind.
  destruct (m w) as [a w'|w'|rc w']; cbn in *; [exact (Hf a w' Hm) | exact Hm | exact I].
Qed.

Lemma HX_ret : forall P (a : A) (Q : A -> iw -> Prop), (forall w, P w -> Q a w) -> HX fl P (aret a) Q.
Proof. intros P a Q H w Hw. exact (H w Hw). Qed.

Lemma HX_weaken : forall P P' (m : AM A) Q, (forall w, P w -> P' w) -> HX fl P' m Q -> HX fl P m Q.
Proof. intros P P' m Q H Hm w Hw. exact (Hm w (H w Hw)). Qed.

Lemma HX_keep : forall M (m : AM A), NL m -> KM m ->
  HX fl (fun w => is_mode (w_s w) = M) m (fun _ w => is_mode (w_s w) = M).
Proof.
  intros M m Hn Hk w Hw. unfold hpostX. destruct (m w) as [a w'|w'|rc w'] eqn:E.
  - rewrite (Hk w a w' E). exact Hw.
  - exfalso. exact (Hn w w' E).
  - exact I.
Qed.

Lemma HX_nl : forall P (m : AM A), NL m -> HX fl P m (fun _ _ => True).
Proof.
  intros P m Hn w _. unfold hpostX. destruct (m w) as [a w'|w'|rc w'] eqn:E; [exact I | | exact I].
  exfalso. exact (Hn w w' E).
Qed.
End HRules.

Lemma SAsX_bind_anyX : forall fl {A B} Ps (m : AM A) (f : A -> AM B),
  SAsX fl Ps m -> (forall a, SAsX fl (fun _ => True) (f a)) -> SAsX fl Ps (abind m f).
Proof.
  intros fl A B Ps m f Hm Hf w Hw. specialize (Hm w Hw). unfold abind.
  destruct (m w) as [a w'|w'|rc w']; cbn in *; [exact (Hf a w' I) | exact Hm | exact I].
Qed.

Lemma SAsX_NEEDBITS_then : forall fl {B} Ps (n : Z) (k : AM B),
  (forall s h b, Ps s -> b < n -> SCN s h b) -> SAsX fl Ps k -> SAsX fl Ps (NEEDBITS n ;; k)%am.
Proof.
  intros fl B Ps n k Hn Hk w Hw. unfold abind. destruct (NEEDBITS n w) as [a w'|w'|rc w'] eqn:E; cbn.
  - apply Hk. rewrite (NEEDBITS_k_run 8 n w a w' E). exact Hw.
  - destruct (NEEDBITS_leave n w w' E) as (S1 & _ & H0 & B1 & _ & _). intros _ _ _ _ _ _.
    apply Hn; [rewrite S1; exact Hw | exact B1].
  - exact I.
Qed.

Lemma SAs_weaken : forall fl {A} (Ps Ps' : inflate_state -> Prop) (m : AM A),
  (forall s, Ps s -> Ps' s) -> SAs fl Ps' m -> SAs fl Ps m.
Proof. intros fl A Ps Ps' m H Hm w Hw. exact (Hm w (H _ Hw)). Qed.

Lemma SAs_pure_then : forall fl {A B} (M : Z) (m : AM A) (f : A -> AM B), NL m -> KM m ->
  (forall a, SAs fl (fun s => is_mode s = M) (f a)) -> SAs fl (fun s => is_mode s = M) (abind m f).
Proof. intros fl A B M m f Hn Hk Hf. exact (SA_pure_then fl M m f Hn Hk Hf). Qed.

End RtBudS.
Ltac km_prim :=
  first [ apply KM_gs | apply KM_gr | apply KM_ur | apply KM_uc
        | (apply KM_us; let s := fresh "s" in intros s; cbv beta;
           first [reflexivity | (destruct (loopZ _ _ _) as [[? ?] ?]; reflexivity)])
        | (apply KM_aux; intros; reflexivity) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** One repeat-code read: its NEEDBITS leave is the second CODELENS stall. *)
Lemma HX_cneed : forall fl (a : inflate_state) (e x : Z),
  16 <= code_val e -> x = (if code_val e =? 16 then 2 else if code_val e =? 17 then 3 else 7) ->
  HX fl (fun w1 => w_s w1 = a /\ is_mode a = CODELENS /\ is_have a < is_nlen a + is_ndist a
                   /\ e = code_at a (is_lencode a) (BITSv (ir_hold (w_r w1)) (is_lenbits a))
                   /\ (code_bits e <= ir_bits (w_r w1) \/ 56 <= ir_bits (w_r w1)))
     (NEEDBITS (code_bits e + x)) (fun _ w => is_mode (w_s w) = CODELENS).
Proof.
  intros fl a e x Hv Hx w1 (S1 & Hm & Hh & E1 & C1). unfold hpostX.
  destruct (NEEDBITS (code_bits e + x) w1) as [u w'|w'|rc w'] eqn:N.
  - rewrite (NEEDBITS_k_run 8 _ w1 u w' N), S1. exact Hm.
  - destruct (NEEDBITS_leave _ _ _ N) as (S2 & _ & _ & B2 & _ & _).
    intros Hsv _ _ _ _ _. rewrite S2, S1 in Hsv |- *.
    unfold sinv in Hsv. cbv zeta in Hsv.
    destruct Hsv as (_ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & HR).
    destruct (HC Hm) as (_ & _ & _ & CT & _). pose proof (HR Hm) as CR.
    pose proof (ctab_bits a (ir_hold (w_r w1)) CT) as Cb. rewrite <- E1 in Cb.
    assert (Hx7 : 2 <= x <= 7) by (subst x; destruct (code_val e =? 16); [| destruct (code_val e =? 17)]; lia).
    pose proof (code_bits_ge e) as Cg.
    assert (Hb0 : 0 <= ir_bits (w_r w1)) by (destruct C1; lia).
    assert (HH : forall n, 0 <= n <= ir_bits (w_r w1) -> n <= 32 ->
                 BITSv (ir_hold (w_r w')) n = BITSv (ir_hold (w_r w1)) n).
    { intros n Hn H32. exact (proj1 (NEEDBITS_k_leave_hold 8 _ w1 w' n N ltac:(lia) Hn H32)). }
    pose proof (proj2 (NEEDBITS_k_leave_hold 8 _ w1 w' 0 N ltac:(lia) ltac:(lia) ltac:(lia))) as Hbb.
    assert (Hcb : code_bits (code_at a (is_lencode a) (BITSv (ir_hold (w_r w1)) (is_lenbits a))) <= ir_bits (w_r w1))
      by (rewrite <- E1; destruct C1; lia).
    pose proof (ctab_reread a (ir_hold (w_r w1)) (ir_hold (w_r w')) (ir_bits (w_r w1)) CT CR HH Hcb) as RR.
    rewrite <- E1 in RR.
    unfold SCN. rewrite Hm.
    cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
      TABLE LENLENS CODELENS Z.eqb Pos.eqb orb].
    split; [exact Hh|]. unfold cstall. right. rewrite RR. rewrite <- Hx.
    split; [destruct C1; lia|]. split; [exact Hv | exact B2].
  - exact I.
Qed.

Section Codelens.
Variable fl : Z.

Ltac hx_keep M :=
  repeat (apply (HX_bind fl _ _ (fun _ w => is_mode (w_s w) = M)); [apply HX_keep; [nl_prim | km_prim] | intros ?]).

Lemma HX_codelens_body : HX fl (fun w => is_mode (w_s w) = CODELENS /\ is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w))
  codelens_body (fun c w' => c = true -> is_mode (w_s w') = CODELENS).
Proof.
  unfold codelens_body.
  apply (HX_bind fl _ _ (fun a w => (is_mode (w_s w) = CODELENS /\ is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w))
                                    /\ w_s w = a)).
  { intros w Hw. cbn. split; [exact Hw | reflexivity]. }
  intros a.
  set (Q1 := fun (e : Z) (w1 : iw) =>
    w_s w1 = a /\ is_mode a = CODELENS /\ is_have a < is_nlen a + is_ndist a
    /\ e = code_at a (is_lencode a) (BITSv (ir_hold (w_r w1)) (is_lenbits a))
    /\ (code_bits e <= ir_bits (w_r w1) \/ 56 <= ir_bits (w_r w1))).
  apply (HX_bind fl _ _ Q1).
  { intros w [[Hm Hh] Ha]. subst a. unfold hpostX.
    destruct (DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w) as [e1 w1|w1|rc w1] eqn:D; [| |exact I].
    - unfold DECODE1 in D. destruct (DECODE_k_run1 _ _ _ _ _ _ _ D code_bits_le1000) as (S1 & E1 & C1).
      unfold Q1. split; [exact S1|]. split; [exact Hm|]. split; [exact Hh|]. split; [exact E1|].
      destruct C1 as [C1|C1]; [left; exact C1 | right; cbn in C1; lia].
    - unfold DECODE1 in D. destruct (DECODE_k_leave _ _ _ _ _ _ D) as (S1 & _ & _ & B1 & _ & _).
      intros _ _ _ _ _ _. rewrite S1. unfold SCN. rewrite Hm.
      cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
        TABLE LENLENS CODELENS Z.eqb Pos.eqb orb].
      split; [exact Hh|]. unfold cstall. left. rewrite S1 in B1. exact B1. }
  intros e. destruct (code_val e <? 16) eqn:V.
  - apply (HX_weaken fl _ (fun w => is_mode (w_s w) = CODELENS)).
    { intros w (S1 & Hm & _). rewrite S1. exact Hm. }
    hx_keep CODELENS. apply HX_ret. intros w Hw _. exact Hw.
  - apply Z.ltb_ge in V.
    apply (HX_bind fl _ _ (fun lc w2 => lc <> None -> is_mode (w_s w2) = CODELENS)).
    + destruct (code_val e =? 16) eqn:V16; [| destruct (code_val e =? 17) eqn:V17].
      * apply (HX_bind fl _ _ (fun _ w => is_mode (w_s w) = CODELENS)).
        { apply (HX_cneed fl a e 2 V). rewrite V16. reflexivity. }
        intros _. hx_keep CODELENS.
        match goal with |- HX _ _ (if ?b then _ else _) _ => destruct b end.
        -- apply (HX_bind fl _ _ (fun _ _ => True)); [apply HX_nl; nl_prim | intros _].
           apply HX_ret. intros w _ H. exfalso. apply H. reflexivity.
        -- cbv zeta. hx_keep CODELENS. apply HX_ret. intros w Hw _. exact Hw.
      * apply (HX_bind fl _ _ (fun _ w => is_mode (w_s w) = CODELENS)).
        { apply (HX_cneed fl a e 3 V). rewrite V16, V17. reflexivity. }
        intros _. hx_keep CODELENS. apply HX_ret. intros w Hw _. exact Hw.
      * apply (HX_bind fl _ _ (fun _ w => is_mode (w_s w) = CODELENS)).
        { apply (HX_cneed fl a e 7 V). rewrite V16, V17. reflexivity. }
        intros _. hx_keep CODELENS. apply HX_ret. intros w Hw _. exact Hw.
    + intros lc. destruct lc as [[len copy]|].
      * apply (HX_weaken fl _ (fun w => is_mode (w_s w) = CODELENS)).
        { intros w H. apply H. discriminate. }
        hx_keep CODELENS.
        match goal with |- HX _ _ (if ?b then _ else _) _ => destruct b end.
        -- apply (HX_bind fl _ _ (fun _ _ => True)); [apply HX_nl; nl_prim | intros _].
           apply HX_ret. intros w _ H. discriminate H.
        -- hx_keep CODELENS. apply HX_ret. intros w Hw _. exact Hw.
      * apply HX_ret. intros w _ H. discriminate H.
Qed.

Lemma SAX_codelens_while : forall k, SAsX fl (fun s => is_mode s = CODELENS) (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while].
  - intros w _. exact I.
  - apply SAsX_gs_then. intros a.
    destruct (is_have a <? is_nlen a + is_ndist a) eqn:G.
    + apply (SAX_bind fl _ (fun c w' => c = true -> is_mode (w_s w') = CODELENS)).
      * intros w [Hm Ha]. cbv beta in Ha. subst a. apply Z.ltb_lt in G.
        pose proof (HX_codelens_body w (conj Hm G)) as HB. unfold hpostX in HB.
        split.
        -- destruct (codelens_body w) as [c w1|w1|rc w1]; cbn in *; [exact I | exact HB | exact I].
        -- intros c w' E. rewrite E in HB. exact HB.
      * intros c. destruct c.
        -- apply (SAX_weaken fl _ (fun w => is_mode (w_s w) = CODELENS)); [intros w H; exact (H eq_refl) | exact IH].
        -- intros w _. exact I.
    + intros w _. exact I.
Qed.
End Codelens.

Lemma SA_lenlens_while1 : forall fl k, SAs fl (fun s => is_mode s = LENLENS) (lenlens_while1 k).
Proof.
  intros fl. induction k as [|k IH]; cbn [lenlens_while1].
  - apply SAs_ret.
  - apply SAs_gs_then. intros a. destruct (is_have a <? is_ncode a) eqn:G.
    + apply SAs_NEEDBITS_then.
      * intros s h b [Hm Ha] Hb. cbv beta in Ha. subst a. apply Z.ltb_lt in G. unfold SCN. rewrite Hm.
        cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_
          COPY TABLE LENLENS Z.eqb Pos.eqb orb].
        split; [exact G | exact Hb].
      * apply (SAs_weaken fl _ (fun s => is_mode s = LENLENS)); [intros s [Hm _]; exact Hm|].
        repeat (apply SAs_pure_then; [nl_prim | km_prim | intros ?]). exact IH.
    + apply SAs_ret.
Qed.

Lemma NL_lenlens_while2 : forall k, NL (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2].
  - apply NL_ret.
  - apply NL_bind; [nl_prim | intros a]. destruct (is_have a <? 19).
    + apply NL_bind; [nl_prim | intros _]. apply NL_bind; [nl_prim | intros _]. exact IH.
    + apply NL_ret.
Qed.

Section Arms2.
Variable iv : ivariant.
Variable fl : Z.

Lemma SAX_CODELENS : SAsX fl (fun s => is_mode s = CODELENS) (arm_CODELENS iv fl).
Proof.
  pose proof (SAX_LEN_ iv fl) as HL.
  unfold arm_CODELENS.
  apply SAsX_bind_anyX; [apply SAX_codelens_while | intros _].
  apply SAsX_nl_then; [nl_prim | intros s].
  destruct (is_mode s =? BAD); [apply SAsX_of_SAs; sa|].
  destruct (arr_get (is_lens s) 256 =? 0); [apply SAsX_of_SAs; sa|].
  match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
    destruct (inflate_table a b c d e f g h) as [[[[ret tbl] next] lb] work] end.
  apply SAsX_nl_then; [nl_prim | intros _].
  apply SAsX_nl_then; [nl_prim | intros _].
  destruct (negb (ret =? 0)); [apply SAsX_of_SAs; sa|].
  apply SAsX_nl_then; [nl_prim | intros s2].
  match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
    destruct (inflate_table a b c d e f g h) as [[[[ret2 tbl2] next2] db] work2] end.
  apply SAsX_nl_then; [nl_prim | intros _].
  apply SAsX_nl_then; [nl_prim | intros _].
  destruct (negb (ret2 =? 0)); [apply SAsX_of_SAs; sa|].
  apply SAsX_set_mode_then.
  destruct (iv_flush_exits iv && (fl =? Z_TREES)) eqn:E.
  - apply SAsX_of_SAs. apply SAs_aleave_flush. right.
    apply andb_prop in E. destruct E as [_ E]. apply Z.eqb_eq in E. exact E.
  - exact HL.
Qed.

Lemma SAX_LENLENS : SAsX fl (fun s => is_mode s = LENLENS) (arm_LENLENS iv fl).
Proof.
  pose proof SAX_CODELENS as HC.
  unfold arm_LENLENS.
  apply SAsX_bind_any; [apply SA_lenlens_while1 | intros _].
  apply SAsX_nl_then; [apply NL_lenlens_while2 | intros _].
  apply SAsX_nl_then; [nl_prim | intros s].
  match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
    destruct (inflate_table a b c d e f g h) as [[[[ret tbl] next] lb] work] end.
  apply SAsX_nl_then; [nl_prim | intros _].
  apply SAsX_nl_then; [nl_prim | intros _].
  destruct (negb (ret =? 0)); [apply SAsX_of_SAs; sa|].
  apply SAsX_nl_then; [nl_prim | intros _].
  apply SAsX_set_mode_then. exact HC.
Qed.

Lemma SAX_TABLE : SAsX fl (fun s => is_mode s = TABLE) (arm_TABLE iv fl).
Proof.
  pose proof SAX_LENLENS as HL.
  unfold arm_TABLE.
  apply SAsX_NEEDBITS_then.
  - intros s h b Hm Hb. unfold SCN. rewrite Hm.
    cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
      TABLE Z.eqb Pos.eqb orb]. exact Hb.
  - repeat (apply SAsX_nl_then; [nl_prim | intros ?]).
    match goal with |- SAsX _ _ (if ?b then _ else _) => destruct b end; [apply SAsX_of_SAs; sa|].
    apply SAsX_nl_then; [nl_prim | intros _].
    apply SAsX_set_mode_then. exact HL.
Qed.

End Arms2.

End RtBudS.
