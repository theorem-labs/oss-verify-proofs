(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeEv.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanTotal ->
   ck/AsanTotal; Spec/AsanFree -> ck/AsanFree (a Require sentence that then names two folders is split by folder); the
   rest word for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); Proof using lines that clear unused section variables on 47 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ModelSafety_Progress.
Import ModelSafety_Progress.AsanTotal ModelSafety_Progress.AsanFree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Section Ev.
Variables (SB PA : Z).

Definition inAP (a n : Z) : Prop :=
  (exists c, 1 <= c <= 31 /\ SB + c * K_REGION <= a /\ a + n <= SB + c * K_REGION + UWIN)
  \/ (exists c, 1 <= c <= 31 /\ SB + c * K_REGION + K_FREEARR_OFF <= a /\ a + n <= SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX)
  \/ (PA <= a /\ a + n <= PA + K_PTRARR_RESERVE).

Definition covG (G : list (Z * Z)) (a n : Z) : Prop :=
  exists g, In g G /\ 0 <= fst g /\ shad (fst g) <= a /\ a + n <= shad (fst g + snd g).

Lemma covG_mono : forall G G' a n, covG G a n -> incl G G' -> covG G' a n.
Proof using . ltac2:(PinC.pin_clear []). intros G G' a n (g & Hin & H) HI. exists g. split; [apply HI; exact Hin| exact
  H]. Qed.

Fixpoint evq {R} (RP : list (Z * Z) -> R -> Prop) (ga : list Z) (G : list (Z * Z)) (b : Z) (t : AM R) {struct t} : Prop :=
  match t with
  | SRet r => RP G r
  | SVis e k =>
    match e with
    | AUndef _ => True
    | AMmap a len prot flags =>
        prot = PROT_RW /\ 0 < len /\ len mod 4096 = 0 /\
        ((flags = F_ANON /\ a = 0 /\
            match ga with
            | l0 :: ga' => len = l0 /\ len <= b /\ forall z, evq RP ga' ((z, len) :: G) (if is_err z then b else b - len) (k z)
            | [] => False
            end)
         \/ (flags = F_FIXED /\ inAP a len /\ len <= b /\ forall z, evq RP ga G (if is_err z then b else b - len) (k z))
         \/ (flags = F_FIXNORES /\ covG G a len /\ forall z, evq RP ga G b (k z)))
    | AMunmap a len => forall z, evq RP ga G b (k z)
    | _ => False
    end
  end.

Lemma evq_mono : forall {R} (RP RP' : list (Z * Z) -> R -> Prop) (t : AM R) ga G G' b b',
  evq RP ga G b t -> incl G G' -> b <= b' ->
  (forall G1 G1' r, incl G1 G1' -> RP G1 r -> RP' G1' r) ->
  evq RP' ga G' b' t.
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP RP' t. induction t as [r|e k IH]; intros ga G G' b b' H HI Hb HRP; cbn in H |- *.
  - eapply HRP; [exact HI| exact H].
  - destruct e as [t0|b0|a len prot flags|a len|a l p|w]; try exact H; try exact I.
    + destruct H as (Hp & Hl & Hm & H). split; [exact Hp|]. split; [exact Hl|]. split; [exact Hm|].
      destruct H as [(Hf & Ha & H)|[(Hf & Hin & Hlb & H)|(Hf & Hc & H)]].
      * left. split; [exact Hf|]. split; [exact Ha|]. destruct ga as [|l0 ga']; [exact H|].
        destruct H as (El & Hlb & H). split; [exact El|]. split; [lia|]. intros z. eapply IH; [exact (H z)| | destruct (is_err z); lia| exact HRP].
        intros g [<-|Hg]; [left; reflexivity| right; apply HI; exact Hg].
      * right; left. split; [exact Hf|]. split; [exact Hin|]. split; [lia|]. intros z. eapply IH; [exact (H z)| exact HI| destruct (is_err z); lia| exact HRP].
      * right; right. split; [exact Hf|]. split; [eapply covG_mono; eauto|]. intros z. eapply IH; [exact (H z)| exact HI| lia| exact HRP].
    + intros z. eapply IH; [exact (H z)| exact HI| exact Hb| exact HRP].
Qed.

Lemma evq_mono_b : forall {R} (RP : list (Z * Z) -> R -> Prop) (t : AM R) ga G b b',
  evq RP ga G b t -> b <= b' -> evq RP ga G b' t.
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP t. induction t as [r|e k IH]; intros ga G b b' H Hb; cbn in H |- *.
  - exact H.
  - destruct e as [t0|b0|a len prot flags|a len|a l p|w]; try exact H; try exact I.
    + destruct H as (Hp & Hl & Hm & H). split; [exact Hp|]. split; [exact Hl|]. split; [exact Hm|].
      destruct H as [(Hf & Ha & H)|[(Hf & Hin & Hlb & H)|(Hf & Hc & H)]].
      * left. split; [exact Hf|]. split; [exact Ha|]. destruct ga as [|l0 ga']; [exact H|].
        destruct H as (El & Hlb & H). split; [exact El|]. split; [lia|]. intros z. eapply IH; [exact (H z)| destruct (is_err z); lia].
      * right; left. split; [exact Hf|]. split; [exact Hin|]. split; [lia|]. intros z. eapply IH; [exact (H z)| destruct (is_err z); lia].
      * right; right. split; [exact Hf|]. split; [exact Hc|]. intros z. eapply IH; [exact (H z)| lia].
    + intros z. eapply IH; [exact (H z)| exact Hb].
Qed.

Lemma evq_aundef : forall {R} RP ga G b w (k : AM R), evq RP ga G b (aundef_ w k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros. cbn. exact I. Qed.


Definition chunk_ok (G : list (Z * Z)) (ch : achunk) : Prop :=
  match ch with
  | CPrim c _ => 1 <= c <= 31
  | CSec mb ms n => In (mb, ms) G /\ 0 < mb /\ 0 <= n /\ PG + rz_size n + n <= ms
  end.

Lemma chunk_ok_mono : forall G G' ch, chunk_ok G ch -> incl G G' -> chunk_ok G' ch.
Proof using . ltac2:(PinC.pin_clear []). intros G G' [c n|mb ms n] H HI; cbn in *; [exact H|]. destruct H as (H1 & H2).
  split; [apply HI; exact H1| exact H2]. Qed.

Lemma Forall_chunk_ok_mono : forall G G' l, Forall (chunk_ok G) l -> incl G G' -> Forall (chunk_ok G') l.
Proof using . ltac2:(PinC.pin_clear []). intros G G' l H HI. eapply Forall_impl; [|exact H]. intros ch Hc. eapply
  chunk_ok_mono; eauto. Qed.

Definition OPB : Z := UWIN + K_FREEARR_MAX.
Lemma OPB_val : OPB = 1610612736. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Definition cls_lw (r : aclass) : Prop :=
  0 <= c_mapped_user r <= K_FREEARR_OFF /\ c_mapped_user r mod K_USER_MAP = 0
  /\ 0 <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0.
Definition LW (st : astate) : Prop :=
  a_space_beg st = SB /\ a_ptr_array st = PA /\ 0 <= a_nres st /\ 8 * a_nres st <= K_PTRARR_RESERVE
  /\ forall c, 1 <= c <= 31 -> cls_lw (get_cls st c).


Lemma LW_put : forall st c r, LW st -> 1 <= c <= 31 -> cls_lw r -> LW (put_cls c r st).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros st c r (S1 & S2 & N0 & N1 & HC) Hc Hr. unfold LW. cbn [a_space_beg a_ptr_array a_nres put_cls set_cls].
  split; [exact S1|]. split; [exact S2|]. split; [exact N0|]. split; [exact N1|].
  intros c' Hc'. destruct (Z.eq_dec c c') as [<-|NE].
  - rewrite get_put_eq. exact Hr.
  - rewrite get_put_ne by exact NE. apply HC. exact Hc'.
Qed.
Lemma LW_cls : forall st c, LW st -> 1 <= c <= 31 -> cls_lw (get_cls st c).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros st c (_ & _ & _ & _ & HC) Hc. apply HC. exact Hc. Qed.
Lemma LW_init_cache : forall st, LW st -> LW (init_cache st).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros st H. unfold init_cache. destruct (a_cinit st); [exact H|].
  exact H. Qed.
Lemma LW_set_nsec : forall v st, LW st -> LW (set_nsec v st). Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros v st H. exact H. Qed.
Lemma LW_set_live : forall v st, LW st -> LW (set_live v st). Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros v st H. exact H. Qed.
Lemma LW_set_next : forall v st, LW st -> LW (set_next v st). Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros v st H. exact H. Qed.
Lemma LW_set_qloc : forall l b st, LW st -> LW (set_qloc l b st). Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros l b st H. exact H. Qed.
Lemma LW_set_qglob : forall l b st, LW st -> LW (set_qglob l b st). Proof using SB PA. ltac2:(PinC.pin_clear [@SB;
  @PA]). intros l b st H. exact H. Qed.



Lemma all_chunks_same_but : forall c st st', same_but c st st' -> all_chunks [] [] st' = all_chunks [] [] st.
Proof using . ltac2:(PinC.pin_clear []).
  intros c st st' (_&_&_&_&_&HL&_&HQ1&_&HQ2&_&_). unfold all_chunks, live_chunks, qbatches. rewrite HL, HQ1, HQ2. reflexivity.
Qed.
Lemma LW_same_but : forall c st st', same_but c st st' -> LW st -> cls_lw (get_cls st' c) -> LW st'.
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros c st st' (E1&E2&E3&_&_&_&_&_&_&_&_&HG) (S1 & S2 & N0 & N1 & HC) Hc'. unfold LW. rewrite E1, E2, E3.
  split; [exact S1|]. split; [exact S2|]. split; [exact N0|]. split; [exact N1|].
  intros c' Hr. destruct (Z.eq_dec c' c) as [->|NE]; [exact Hc'|]. rewrite HG by exact NE. apply HC. exact Hr.
Qed.

Lemma mod_sub_mult : forall x y m, 0 < m -> x mod m = 0 -> y mod m = 0 -> (x - y) mod m = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros x y m Hm Hx Hy. rewrite Zminus_mod, Hx, Hy. reflexivity.
Qed.

Lemma evq_poison0 : forall {R} RP ga G b (k : AM R) addr size g,
  In g G -> 0 <= fst g -> fst g <= addr -> 0 <= size -> addr + size <= fst g + snd g ->
  evq RP ga G b k -> evq RP ga G b (poison0 addr size k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G b k addr size g Hg Hg0 Ha Hs Hhi Hk. unfold poison0. exact Hk.
Qed.

Lemma user_in_win : forall st c x y, LW st -> 1 <= c <= 31 -> 0 <= x -> 0 <= y -> x + y <= UWIN ->
  inAP (region_beg st c + x) y.
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros st c x y (S1 & _) Hc Hx Hy Hxy. left. exists c. unfold
  region_beg. rewrite S1. split; [exact Hc|]. lia. Qed.
Lemma freearr_in_win : forall st c x y, LW st -> 1 <= c <= 31 -> 0 <= x -> 0 <= y -> x + y <= K_FREEARR_MAX ->
  inAP (region_beg st c + K_FREEARR_OFF + x) y.
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros st c x y (S1 & _) Hc Hx Hy Hxy. right; left. exists c.
  unfold region_beg. rewrite S1. split; [exact Hc|]. lia. Qed.
Lemma UWIN_FM_pos : 0 <= UWIN /\ 0 <= K_FREEARR_MAX /\ 0 <= K_PTRARR_COMMIT <= OPB.
Proof using . ltac2:(PinC.pin_clear []). unfold OPB, UWIN, K_FREEARR_MAX, K_PTRARR_COMMIT. lia. Qed.

Lemma evq_ensure_free_array : forall {R} RP ga G st c nf (k : astate -> bool -> AM R) b,
  LW st -> 1 <= c <= 31 -> 0 <= b ->
  (forall st' ok, LW st' -> same_but c st st' -> evq RP ga G b (k st' ok)) ->
  evq RP ga G (K_FREEARR_MAX + b) (ensure_free_array st c nf k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G st c nf k b HL Hc Hb Hk. pose proof (LW_cls st c HL Hc) as (U1 & U2 & F1 & F2).
  pose proof UWIN_FM_pos as (_ & FM0 & _).
  unfold ensure_free_array.
  destruct (nf * 4 <=? _) eqn:E1. { eapply evq_mono_b; [apply (Hk st true HL (same_but_refl c st))| lia]. }
  destruct (K_FREEARR_MAX <? _) eqn:E2. { apply evq_aundef. }
  apply Z.leb_gt in E1. apply Z.ltb_ge in E2. assert (Hnf : 0 <= nf) by lia.
  pose proof (rup_freearr_bounds (nf * 4) ltac:(lia)) as RB.
  pose proof (rup_mod (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)) as RM.
  pose proof (rup_ge (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)) as RG.
  set (nm := rup (nf * 4) K_FREEARR_MAP) in *.
  assert (D : (4096 | K_FREEARR_MAP)) by (exists 64; reflexivity).
  cbn -[evq Z.sub Z.add Z.mul rup region_beg K_FREEARR_OFF K_FREEARR_MAX nm get_cls put_cls cls_set_mapped_free_array fixed_answer_ok is_err].
  split; [reflexivity|]. split; [lia|]. split.
  { assert (M1 : nm mod 4096 = 0) by (apply Znumtheory.Zdivide_mod; apply (div4096_of_mod nm K_FREEARR_MAP); [exact D| unfold K_FREEARR_MAP; lia| exact RM]).
    assert (M2 : c_mapped_free_array (get_cls st c) mod 4096 = 0) by (apply Znumtheory.Zdivide_mod; apply (div4096_of_mod _ K_FREEARR_MAP); [exact D| unfold K_FREEARR_MAP; lia| exact F2]).
    apply mod_sub_mult; [lia| exact M1| exact M2]. }
  right; left. split; [reflexivity|]. split.
  { apply (freearr_in_win st c); auto; lia. }
  set (r' := cls_set_mapped_free_array nm (get_cls st c)).
  assert (Hr' : cls_lw r') by (unfold r', cls_lw; cbn; lia).
  assert (HL' : LW (put_cls c r' st)) by (apply LW_put; auto).
  split; [lia|].
  intros z. destruct (negb (fixed_answer_ok _ z)); [apply evq_aundef|]. destruct (is_err z).
  - eapply evq_mono_b; [apply (Hk st false HL (same_but_refl c st))| lia].
  - eapply evq_mono_b; [apply Hk; [exact HL'| apply same_but_put]| lia].
Qed.

Lemma evq_populate : forall {R} RP ga G st c req (k : astate -> bool -> AM R) b,
  LW st -> 1 <= c <= 31 -> 0 <= b ->
  (forall st' ok, LW st' -> same_but c st st' -> evq RP ga G b (k st' ok)) ->
  evq RP ga G (UWIN + (K_FREEARR_MAX + b)) (populate_free_array st c req k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G st c req k b HL Hc Hb Hk. pose proof (LW_cls st c HL Hc) as (U1 & U2 & F1 & F2).
  pose proof UWIN_FM_pos as (UW0 & FM0 & _).
  unfold populate_free_array. cbv zeta.
  assert (AFTER : forall st1, LW st1 -> same_but c st st1 ->
    evq RP ga G (K_FREEARR_MAX + b)
      (ensure_free_array st1 c (c_num_freed (get_cls st1 c) + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c)
         (fun st2 ok => if negb ok then k st2 false else
            k (put_cls c (cls_set_allocated_user (c_allocated_user (get_cls st2 c) + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c * size_of_class c)
                            (cls_set_num_freed (c_num_freed (get_cls st1 c) + (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size_of_class c) (get_cls st2 c))) st2) true))).
  { intros st1 HL1 HS1. apply evq_ensure_free_array; auto.
    intros st2 ok HL2 HS2. destruct ok; cbn [negb].
    - set (r3 := cls_set_allocated_user _ (cls_set_num_freed _ (get_cls st2 c))).
      assert (Hr3 : cls_lw r3) by (pose proof (LW_cls st2 c HL2 Hc) as X; unfold r3, cls_lw in *; cbn; exact X).
      apply Hk; [apply LW_put; auto| eapply same_but_trans; [eapply same_but_trans; [exact HS1| exact HS2]| apply same_but_put]].
    - apply Hk; [exact HL2| eapply same_but_trans; [exact HS1| exact HS2]]. }
  destruct (_ <=? c_mapped_user (get_cls st c)) eqn:E1. { eapply evq_mono_b; [apply AFTER; [exact HL| apply same_but_refl]| lia]. }
  apply Z.leb_gt in E1.
  set (ums := rup _ K_USER_MAP).
  destruct (K_FREEARR_OFF <? _) eqn:E2. { apply evq_aundef. }
  apply Z.ltb_ge in E2.
  destruct (UWIN <? _) eqn:E3. { apply evq_aundef. }
  apply Z.ltb_ge in E3.
  pose proof (rup_ge (c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) K_USER_MAP ltac:(unfold K_USER_MAP; lia)) as RG. fold ums in RG.
  pose proof (rup_mod (c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) K_USER_MAP ltac:(unfold K_USER_MAP; lia)) as RM. fold ums in RM.
  assert (D : (4096 | K_USER_MAP)) by (exists 64; reflexivity).
  set (r' := cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)).
  assert (Hr' : cls_lw r').
  { unfold r', cls_lw; cbn. split; [lia|]. split; [| split; [exact F1| exact F2]].
    rewrite Z.add_mod, U2, RM by (unfold K_USER_MAP; lia). reflexivity. }
  assert (HL' : LW (put_cls c r' st)) by (apply LW_put; auto).
  cbn -[evq Z.sub Z.add Z.mul Z.div rup region_beg K_FREEARR_OFF K_FREEARR_MAX UWIN ums get_cls put_cls cls_set_mapped_user cls_set_allocated_user cls_set_num_freed
        fixed_answer_ok is_err ensure_free_array size_of_class].
  split; [reflexivity|]. split; [lia|]. split.
  { apply Znumtheory.Zdivide_mod. apply (div4096_of_mod ums K_USER_MAP); [exact D| unfold K_USER_MAP; lia| exact RM]. }
  right; left. split; [reflexivity|]. split.
  { apply (user_in_win st c); auto; lia. }
  split; [lia|].
  intros z. destruct (negb (fixed_answer_ok _ z)); [apply evq_aundef|]. destruct (is_err z).
  - eapply evq_mono_b; [apply (Hk st false HL (same_but_refl c st))| lia].
  - eapply evq_mono_b; [apply AFTER; [exact HL'| apply same_but_put]| lia].
Qed.

Definition frq (st st' : astate) : Prop :=
  a_live st' = a_live st /\ a_qloc st' = a_qloc st /\ a_qglob st' = a_qglob st /\ a_next st' = a_next st.
Lemma frq_refl : forall st, frq st st. Proof using . ltac2:(PinC.pin_clear []). intros. unfold frq. auto. Qed.
Lemma frq_trans : forall a b c, frq a b -> frq b c -> frq a c.
Proof using . ltac2:(PinC.pin_clear []). intros a b c (A1&A2&A3&A4) (B1&B2&B3&B4). unfold frq. rewrite B1, B2, B3, B4.
  auto. Qed.
Lemma frq_same_but : forall c st st', same_but c st st' -> frq st st'.
Proof using . ltac2:(PinC.pin_clear []). intros c st st' (_&_&_&_&_&HL&HN&HQ1&_&HQ2&_&_). unfold frq. auto. Qed.
Lemma frq_init_cache : forall st, frq st (init_cache st).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold init_cache. destruct (a_cinit st); [apply frq_refl|]. unfold
  frq. auto. Qed.
Lemma frq_put : forall st c r, frq st (put_cls c r st). Proof using . ltac2:(PinC.pin_clear []). intros. unfold frq.
  auto. Qed.
Lemma all_chunks_frq : forall st st', frq st st' -> all_chunks [] [] st' = all_chunks [] [] st.
Proof using . ltac2:(PinC.pin_clear []). intros st st' (A&B&C&_). unfold all_chunks, live_chunks, qbatches. rewrite A,
  B, C. reflexivity. Qed.

Lemma evq_cache_alloc : forall {R} RP ga G st c (k : astate -> bool -> AM R) b,
  LW st -> 1 <= c <= 31 -> 0 <= b ->
  (forall st' ok, LW st' -> frq st st' -> evq RP ga G b (k st' ok)) ->
  evq RP ga G (OPB + b) (cache_alloc st c k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G st c k b HL Hc Hb Hk. pose proof UWIN_FM_pos as (UW0 & FM0 & _).
  replace (OPB + b) with (UWIN + (K_FREEARR_MAX + b)) by (unfold OPB; lia).
  unfold cache_alloc. cbv zeta.
  destruct (0 <? _).
  { set (r' := cls_set_count _ _). assert (Hr' : cls_lw r') by (pose proof (LW_cls st c HL Hc) as X; exact X).
    eapply evq_mono_b; [apply Hk; [apply LW_put; auto| apply frq_put]| lia]. }
  pose proof (LW_init_cache st HL) as HL1.
  assert (TAKE : forall st2, LW st2 -> frq st st2 ->
    evq RP ga G b
      (if c_num_freed (get_cls st2 c) <? max_count (init_cache st) c / 2 then aundef_ (UCheck 229) (k st2 false)
       else k (put_cls c (cls_set_count (max_count (init_cache st) c / 2 - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c) - max_count (init_cache st) c / 2) (get_cls st2 c))) st2) true)).
  { intros st2 HL2 HF2. destruct (_ <? _); [apply evq_aundef|].
    set (r' := cls_set_count _ _). assert (Hr' : cls_lw r') by (pose proof (LW_cls st2 c HL2 Hc) as X; exact X).
    apply Hk; [apply LW_put; auto| eapply frq_trans; [exact HF2| apply frq_put]]. }
  destruct (_ <=? _).
  - eapply evq_mono_b; [apply TAKE; [exact HL1| apply frq_init_cache]| lia].
  - apply evq_populate; auto.
    intros st2 ok HL2 HS2. destruct ok.
    + apply TAKE; [exact HL2| eapply frq_trans; [apply frq_init_cache| eapply frq_same_but; exact HS2]].
    + apply Hk; [exact HL2| eapply frq_trans; [apply frq_init_cache| eapply frq_same_but; exact HS2]].
Qed.

Lemma land_lnot7 : forall n, 0 <= n -> 0 <= Z.land n (Z.lnot 7) <= n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. pose proof (Z.div_mod n (2^3) ltac:(lia)). pose proof (Z.mod_pos_bound n (2^3) ltac:(lia)). lia.
Qed.
Lemma rz_size_large : forall n, 64512 < n -> rz_size n = 2048.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold rz_size, rz_log. repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia).
  reflexivity. Qed.
Lemma sec_map_size_mod : forall n, sec_map_size n mod 4096 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold sec_map_size. rewrite Z.add_mod, rup_mod by (unfold PG; lia).
  reflexivity. Qed.

Lemma evq_large_alloc : forall {R} RESV RP G st n (k : astate -> option achunk -> AM R) b,
  LW st -> 64512 < n <= 2^40 -> 0 <= b ->
  (forall G' st' och, incl G G' -> LW st' -> frq st st' ->
     (forall ch, och = Some ch -> chunk_ok G' ch /\ ch = CSec (match ch with CSec mb _ _ => mb | _ => 0 end) (sec_map_size n) n) ->
     evq RP [] G' b (k st' och)) ->
  evq RP [sec_map_size n] G (sec_map_size n + (K_PTRARR_COMMIT + b)) (large_alloc ATOP RESV st n k).
Proof using rc SB PA. ltac2:(PinC.pin_clear [@rc; @SB; @PA]).
  intros R RESV RP G st n k b HL Hn Hb Hk. pose proof HL as (S1 & S2 & N0 & N1 & HC).
  pose proof (sec_map_size_ge n ltac:(lia)) as SG. pose proof (rz_size_large n ltac:(lia)) as RZ.
  assert (KP0 : 0 <= K_PTRARR_COMMIT) by (unfold K_PTRARR_COMMIT; lia).
  unfold large_alloc. cbv zeta. cbn [evq ev].
  split; [reflexivity|]. split; [lia|]. split; [apply sec_map_size_mod|].
  left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  intros z. destruct (negb (mmap_answer_ok ATOP _ z)) eqn:E0; [apply evq_aundef|].
  destruct (is_err z) eqn:E1.
  { eapply evq_mono_b; [apply (Hk ((z, sec_map_size n) :: G) st None); auto| lia].
    - intros g Hg; right; exact Hg. - apply frq_refl. - intros ch H; discriminate. }
  assert (Hz : 0 < z). { unfold mmap_answer_ok in E0. rewrite E1 in E0. cbn [orb] in E0. apply Bool.negb_false_iff in E0.
                         repeat (apply andb_prop in E0 as [E0 ?]). apply Z.ltb_lt in E0. exact E0. }
  destruct (negb (avoids_all z (sec_map_size n) (RESV ++ asec_ranges st))) eqn:E2; [apply evq_aundef|].
  set (ch := CSec z (sec_map_size n) n).
  assert (CH : forall G', In (z, sec_map_size n) G' -> chunk_ok G' ch /\ ch = CSec z (sec_map_size n) n).
  { intros G' HinG. split; [|reflexivity]. unfold ch, chunk_ok. split; [exact HinG|]. split; [lia|]. split; [lia|]. rewrite RZ. unfold PG. lia. }
  destruct (a_nsec st =? a_nres st).
  - destruct (K_PTRARR_RESERVE <? _) eqn:E3; [apply evq_aundef|]. apply Z.ltb_ge in E3.
    cbn [evq ev].
    split; [reflexivity|]. split; [unfold K_PTRARR_COMMIT; lia|]. split; [reflexivity|].
    right; left. split; [reflexivity|]. split.
    { right; right. rewrite S2. unfold K_PTRARR_COMMIT, K_CHUNKS_BLOCK, K_PTRARR_RESERVE in *. lia. }
    assert (HLn : LW (set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st))).
    { unfold LW. cbn [a_space_beg a_ptr_array a_nres set_nres set_nsec]. split; [exact S1|]. split; [exact S2|].
      split; [unfold K_CHUNKS_BLOCK; lia|]. split; [unfold K_CHUNKS_BLOCK, K_PTRARR_RESERVE in *; lia|]. intros c Hc. apply HC. exact Hc. }
    split; [lia|].
    intros r. destruct (negb (fixed_answer_ok _ r)); [apply evq_aundef|]. destruct (is_err r); [apply evq_aundef|].
    eapply evq_mono_b; [apply Hk; [intros g Hg; right; exact Hg| exact HLn| unfold frq; auto|]| lia].
    intros ch0 [= <-]. apply CH. left; reflexivity.
  - eapply evq_mono_b; [apply Hk; [intros g Hg; right; exact Hg| apply LW_set_nsec; exact HL| unfold frq; auto|]| lia].
    intros ch0 [= <-]. apply CH. left; reflexivity.
Qed.

Definition RPst (G : list (Z * Z)) (st' : astate) : Prop := LW st' /\ Forall (chunk_ok G) (all_chunks [] [] st').
Definition RPm (G : list (Z * Z)) (r : astate * option AsanCtrl.aptr) : Prop := let (st', _) := r in RPst G st'.

Lemma all_chunks_live_insert : forall G st id ch,
  (a_live st) !! id = None -> chunk_ok G ch -> Forall (chunk_ok G) (all_chunks [] [] st) ->
  Forall (chunk_ok G) (all_chunks [] [] (set_live (<[id := ch]> (a_live st)) st)).
Proof using . ltac2:(PinC.pin_clear []).
  intros G st id ch Hn Hch HF. unfold all_chunks in *. cbn [app] in *.
  apply Forall_app in HF as [HF1 HF2]. apply Forall_app. split.
  - eapply Permutation_Forall; [apply Permutation_sym; apply live_chunks_insert; exact Hn|]. constructor; assumption.
  - unfold qbatches in *. cbn [app a_qloc a_qglob set_live] in *. exact HF2.
Qed.

Definition next_fresh (st : astate) : Prop := forall id ch, (a_live st) !! id = Some ch -> (id < a_next st)%N.

Lemma evq_amalloc : forall RESV G st n,
  LW st -> Forall (chunk_ok G) (all_chunks [] [] st) -> next_fresh st -> 0 <= n ->
  evq RPm (if is_primary n then [] else [sec_map_size n]) G (OPB + (if is_primary n then 0 else sec_map_size n)) (amalloc ATOP RESV st n).
Proof using rc SB PA. ltac2:(PinC.pin_clear [@rc; @SB; @PA]).
  intros RESV G st n HL HF HNF Hn. unfold amalloc. cbv zeta.
  destruct (_ || _) eqn:E0.
  { unfold RPm, RPst. split; [exact HL| exact HF]. }
  apply Bool.orb_false_iff in E0 as [E0a E0b]. apply Z.ltb_ge in E0a. apply Z.ltb_ge in E0b.
  assert (FIN : forall G' st1 ch b, incl G G' -> LW st1 -> frq st st1 -> chunk_ok G' ch ->
            (forall mb ms n0, ch = CSec mb ms n0 -> n0 = n) ->
            evq RPm [] G' b
              (match ch with
               | CPrim _ _ => aret (set_next (N.succ (a_next st1)) (set_live (<[a_next st1:=ch]> (a_live st1)) st1), Some (a_next st1))
               | CSec _ _ _ => poison0 (chunk_user_beg ch) (Z.land n (Z.lnot 7)) (aret (set_next (N.succ (a_next st1)) (set_live (<[a_next st1:=ch]> (a_live st1)) st1), Some (a_next st1)))
               end)).
  { intros G' st1 ch b HI HL1 HF1 Hch Hchn.
    assert (HNF1 : (a_live st1) !! (a_next st1) = None).
    { destruct HF1 as (EL & _ & _ & EN). destruct ((a_live st1) !! (a_next st1)) as [c0|] eqn:E; [|reflexivity].
      exfalso. rewrite EL, EN in E. pose proof (HNF _ _ E). lia. }
    assert (POST : RPm G' (set_next (N.succ (a_next st1)) (set_live (<[a_next st1:=ch]> (a_live st1)) st1), Some (a_next st1))).
    { unfold RPm, RPst. split; [apply LW_set_next, LW_set_live; exact HL1|].
      unfold all_chunks. cbn [app]. apply all_chunks_live_insert; [exact HNF1| exact Hch|].
      rewrite (all_chunks_frq st st1 HF1). eapply Forall_chunk_ok_mono; eauto. }
    destruct ch as [c0 n0|mb ms n0]; [exact POST|].
    cbn in Hch. destruct Hch as (Hin & Hmb & Hn0 & Hms). specialize (Hchn mb ms n0 eq_refl). subst n0.
    pose proof (land_lnot7 n Hn) as LN. pose proof (rz_log_range n). assert (0 <= rz_size n) by (unfold rz_size; rewrite Z.shiftl_mul_pow2 by lia; lia).
    apply (evq_poison0 RPm [] G' b _ _ _ (mb, ms)); auto; cbn [fst snd chunk_user_beg]; unfold PG in *; lia. }
  destruct (is_primary n) eqn:EP.
  - pose proof (primary_class_facts n Hn EP) as (C1 & _).
    apply evq_cache_alloc; [exact HL| lia| lia|]. intros st1 ok HL1 HF1. destruct ok.
    + apply (FIN G st1 (CPrim (class_id (needed_size n)) n)); auto. { apply incl_refl. } { cbn. lia. } { intros; discriminate. }
    + unfold RPm, RPst. split; [exact HL1|]. rewrite (all_chunks_frq st st1 HF1). exact HF.
  - pose proof (not_primary_large n Hn EP) as NL.
    pose proof UWIN_FM_pos as (_ & _ & KP).
    replace (OPB + sec_map_size n) with (sec_map_size n + (K_PTRARR_COMMIT + (OPB - K_PTRARR_COMMIT))) by lia.
    apply evq_large_alloc; [exact HL| lia| lia|]. intros G' st1 och HI HL1 HF1 HCH. destruct och as [ch|].
    + destruct (HCH ch eq_refl) as [Hch Ech]. apply (FIN G' st1 ch); auto. intros mb ms n0 E. rewrite E in Ech. congruence.
    + unfold RPm, RPst. split; [exact HL1|]. rewrite (all_chunks_frq st st1 HF1). eapply Forall_chunk_ok_mono; eauto.
Qed.

Definition QOK (G : list (Z * Z)) (st : astate) : Prop := Forall (chunk_ok G) (all_chunks [] [] st).

Lemma QOK_frq : forall G st st', frq st st' -> QOK G st -> QOK G st'.
Proof using . ltac2:(PinC.pin_clear []). intros G st st' HF H. unfold QOK. rewrite (all_chunks_frq st st' HF). exact H.
  Qed.
Lemma QOK_mono : forall G G' st, QOK G st -> incl G G' -> QOK G' st.
Proof using . ltac2:(PinC.pin_clear []). intros. eapply Forall_chunk_ok_mono; eauto. Qed.
Lemma QOK_parts : forall G st, QOK G st <-> Forall (chunk_ok G) (live_chunks st) /\ Forall (chunk_ok G) (qchunks (a_qloc st)) /\ Forall (chunk_ok G) (qchunks (a_qglob st)).
Proof using . ltac2:(PinC.pin_clear []).
  intros G st. unfold QOK, all_chunks, qbatches. cbn [app]. rewrite qchunks_app, !Forall_app. tauto.
Qed.

Lemma batch_K : 1 <= K_BATCH_CLASS <= 31. Proof using . ltac2:(PinC.pin_clear []). unfold K_BATCH_CLASS. lia. Qed.

Lemma evq_drain : forall {R} RP ga G st (k : astate -> AM R) b,
  LW st -> QOK G st ->
  (forall st', LW st' -> QOK G st' -> evq RP ga G b (k st')) ->
  evq RP ga G b (drain st k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G st k b HL HQ Hk. pose proof (proj1 (QOK_parts G st) HQ) as (Q1 & Q2 & Q3).
  unfold drain. cbv zeta. set (st1 := set_qglob _ _ (set_qloc [] 0 st)).
  assert (HQ1 : QOK G st1). { apply QOK_parts. cbn. split; [exact Q1|]. split; [constructor|]. rewrite qchunks_app. apply Forall_app. auto. }
  assert (HL1 : LW st1) by exact HL.
  destruct (Q_MAX <? _).
  - apply evq_aundef.
  - apply Hk; [exact HL1| exact HQ1].
Qed.

Lemma qchunks_rev_snoc : forall P rl b,
  Forall P (qchunks (rev (b :: rl))) <-> Forall P (qchunks (rev rl)) /\ Forall P (b_chunks b).
Proof using . ltac2:(PinC.pin_clear []). intros P rl b. cbn [rev]. rewrite qchunks_app, Forall_app, qchunks_cons. cbn.
  rewrite app_nil_r. tauto. Qed.

Lemma evq_enqueue : forall {R} RP ga G st ch (k : astate -> AM R) b,
  LW st -> QOK G st -> chunk_ok G ch -> 0 <= b ->
  (forall st', LW st' -> QOK G st' -> evq RP ga G b (k st')) ->
  evq RP ga G (OPB + b) (enqueue st ch k).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros R RP ga G st ch k b HL HQ Hch Hb Hk. pose proof (proj1 (QOK_parts G st) HQ) as (Q1 & Q2 & Q3).
  pose proof UWIN_FM_pos as (UW0 & FM0 & _).
  unfold enqueue. cbv zeta.
  assert (NEW : forall st0, LW st0 -> frq st st0 ->
    evq RP ga G (OPB + b)
      (cache_alloc st0 K_BATCH_CLASS (fun st1 ok => if negb ok then aundef_ USpin (k st1)
         else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]]) (a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES) st1)))).
  { intros st0 HL0 HF0. apply evq_cache_alloc; [exact HL0| apply batch_K| exact Hb|]. intros st1 ok HL1 HF1. destruct ok; cbn [negb]; [|apply evq_aundef].
    apply Hk; [apply LW_set_qloc; exact HL1|].
    pose proof (QOK_frq G st st1 (frq_trans _ _ _ HF0 HF1) HQ) as HQ1. apply QOK_parts in HQ1 as (R1 & R2 & R3).
    apply QOK_parts. cbn [a_qloc a_qglob set_qloc a_live]. split; [exact R1|]. split; [| exact R3].
    rewrite qchunks_app, Forall_app. split; [exact R2|]. rewrite qchunks_cons. cbn. constructor; [exact Hch| constructor]. }
  destruct (rev (a_qloc st)) as [|b0 rl] eqn:ER.
  - apply NEW; [exact HL| apply frq_refl].
  - destruct (b_count b0 =? Q_BATCH). { apply NEW; [exact HL| apply frq_refl]. }
    eapply evq_mono_b; [apply Hk; [apply LW_set_qloc; exact HL|]| unfold OPB; lia].
    apply QOK_parts. cbn [a_qloc a_qglob set_qloc a_live]. split; [exact Q1|]. split; [| exact Q3].
    assert (E : a_qloc st = rev (b0 :: rl)) by (rewrite <- ER, rev_involutive; reflexivity).
    rewrite E in Q2. apply qchunks_rev_snoc in Q2 as [Q2a Q2b]. apply qchunks_rev_snoc. split; [exact Q2a|]. cbn. constructor; assumption.
Qed.

Lemma evq_afree : forall G st id,
  LW st -> QOK G st ->
  evq RPst [] G (OPB + 0) (afree st (Some id)).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros G st id HL HQ. pose proof (proj1 (QOK_parts G st) HQ) as (Q1 & Q2 & Q3). unfold afree.
  destruct ((a_live st) !! id) as [ch|] eqn:Hl; [|apply evq_aundef]. cbv zeta.
  pose proof (live_chunks_delete st id ch Hl) as HPl.
  pose proof (Permutation_Forall HPl Q1) as Q1'. apply Forall_cons_iff in Q1' as [Hch Q1d].
  set (st1 := set_live (delete id (a_live st)) st).
  assert (HQ1 : QOK G st1). { apply QOK_parts. cbn [a_qloc a_qglob st1 set_live]. split; [exact Q1d|]. auto. }
  assert (HL1 : LW st1) by exact HL.
  assert (AFTER : forall st2, LW st2 -> QOK G st2 ->
    evq RPst [] G 0 (if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2)).
  { intros st2 HL2 HQ2. destruct (Q_CACHE <? _).
    - apply evq_drain; [exact HL2| exact HQ2|]. intros st3 HL3 HQ3. cbn. split; assumption.
    - cbn. split; assumption. }
  destruct (chunk_size ch <=? Q_MAX).
  - apply evq_enqueue; [exact HL1| exact HQ1| exact Hch| lia|]. intros st2 HL2 HQ2. apply AFTER; [exact HL2| exact HQ2].
  - apply evq_aundef.
Qed.

Lemma evq_afree_none : forall G st, LW st -> QOK G st -> evq RPst [] G (OPB + 0) (afree st None).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]). intros G st HL HQ. cbn. split; assumption. Qed.

Lemma evq_aannotate : forall G st p cap old new ch,
  LW st -> QOK G st -> (a_live st) !! p = Some ch -> cap <= chunk_size ch ->
  evq RPst [] G (OPB + 0) (aannotate st p cap old new).
Proof using SB PA. ltac2:(PinC.pin_clear [@SB; @PA]).
  intros G st p cap old new ch HL HQ Hl Hcap. pose proof (proj1 (QOK_parts G st) HQ) as (Q1 & Q2 & Q3). unfold aannotate. rewrite Hl.
  assert (RET : evq RPst [] G (OPB + 0) (aret st)) by (cbn; split; assumption).
  destruct (negb _) eqn:E1; [apply evq_aundef|].
  apply Bool.negb_false_iff in E1. repeat (apply andb_prop in E1 as [E1 ?]).
  apply Z.leb_le in E1. apply Z.leb_le in H1. apply Z.leb_le in H0. apply Z.leb_le in H.
  destruct (2 ^ 40 <? cap); [apply evq_aundef|].
  destruct (old =? new); [exact RET|].
  destruct (negb (Z.land cap 7 =? 0) && _); [apply evq_aundef|].
  destruct (old <? new) eqn:E2; [|exact RET]. apply Z.ltb_lt in E2.
  assert (Hch : chunk_ok G ch).
  { pose proof (live_chunks_delete st p ch Hl) as HPl. pose proof (Permutation_Forall HPl Q1) as X. apply Forall_cons_iff in X as [X _]. exact X. }
  destruct ch as [c n|mb ms n]; [exact RET|]. cbv zeta. cbn in Hcap.
  destruct (rdn old 8 <? rdn new 8) eqn:E3; [|exact RET]. apply Z.ltb_lt in E3.
  cbn in Hch. destruct Hch as (Hin & Hmb & Hn & Hms).
  pose proof (rdn_le new 8 ltac:(lia)). pose proof (rdn_le old 8 ltac:(lia)).
  assert (0 <= rdn old 8) by (unfold rdn; apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia| lia]).
  pose proof (rz_log_range n). assert (0 <= rz_size n) by (unfold rz_size; rewrite Z.shiftl_mul_pow2 by lia; lia).
  apply (evq_poison0 RPst [] G _ _ _ _ (mb, ms)); auto; cbn [fst snd chunk_user_beg]; unfold PG in *; lia.
Qed.
End Ev.
End CANSEC1.
