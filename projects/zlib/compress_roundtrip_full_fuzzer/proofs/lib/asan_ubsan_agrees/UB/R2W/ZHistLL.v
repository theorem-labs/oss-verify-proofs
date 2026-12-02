(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 arms of rt14 spec/zmodel/InflateArms (LEN's fast path needs bits < 8).  Edits marked [14]. *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistLL — layer 2: TABLE and LENLENS run into CODELENS (pc-inflate,           ; Z1's S2)

    - [ll1_frame] / [ll2_frame]: the two LENLENS loops leave [FR], the length of [lens] and the mode alone.
    - [LockR_LENLENS_g]: LENLENS at [QLL] (counts in range, array lengths, room) reaches CODELENS at [QCL].
    - [LockR_TABLE_g]: TABLE at [QTB] (array lengths, room) reaches LENLENS at [QLL]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistCL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZCodeLens.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LFR (w w' : iw) : Prop :=
  FR w w' /\ arr_len (is_lens (w_s w')) = arr_len (is_lens (w_s w)) /\ is_mode (w_s w') = is_mode (w_s w).

Lemma LFR_refl : forall w, LFR w w.
Proof. intros w. split; [apply FR_refl | split; reflexivity]. Qed.

Lemma len_lens_set : forall S i v h,
  arr_len (is_lens (iset_have (iset_lens S (arr_set (is_lens S) i v)) h)) = arr_len (is_lens S).
Proof. intros S i v h. exact (arr_len_set (is_lens S) i v). Qed.

Lemma ll1_frame : forall k w w', lenlens_while1 k w = ARun tt w' -> LFR w w'.
Proof.
  induction k as [|k IH]; intros w w' E; cbn [lenlens_while1] in E.
  - unfold aret in E. injection E as <-. apply LFR_refl.
  - apply bind_arun in E. destruct E as (s0 & w0 & E0 & E). unfold gs in E0. injection E0 as <- <-. cbv beta in E.
    destruct (is_have (w_s w) <? is_ncode (w_s w)); cbv beta iota in E.
    + apply bind_arun in E. destruct E as (x1 & w1 & E1 & E). unfold NEEDBITS in E1.
      pose proof (needbits_frame _ _ _ _ _ E1) as F1. pose proof (FR_of_BFr _ _ F1) as G1. destruct F1 as (S1 & _).
      destruct w1 as [s1 c1 r1]. cbn [w_s] in S1. subst s1. clear E1.
      cbv [abind BITS gr gs set_lens us DROPBITS ur wset_s wset_r] in E. cbn [w_s w_c w_r] in E.
      pose proof (IH _ _ E) as (G2 & L2 & M2).
      split; [| split].
      * apply (FR_trans _ _ _ G1). eapply FR_trans; [| exact G2]. unfold FR. repeat split.
      * rewrite L2. exact (len_lens_set _ _ _ _).
      * rewrite M2. reflexivity.
    + unfold aret in E. injection E as <-. apply LFR_refl.
Qed.

Lemma ll2_frame : forall k w w', lenlens_while2 k w = ARun tt w' -> LFR w w'.
Proof.
  induction k as [|k IH]; intros w w' E; cbn [lenlens_while2] in E.
  - unfold aret in E. injection E as <-. apply LFR_refl.
  - apply bind_arun in E. destruct E as (s0 & w0 & E0 & E). unfold gs in E0. injection E0 as <- <-. cbv beta in E.
    destruct (is_have (w_s w) <? 19); cbv beta iota in E.
    + cbv [abind set_lens us wset_s] in E. cbn [w_s w_c w_r] in E.
      pose proof (IH _ _ E) as (G2 & L2 & M2).
      split; [| split].
      * eapply FR_trans; [| exact G2]. unfold FR. repeat split.
      * rewrite L2. exact (len_lens_set _ _ _ _).
      * rewrite M2. reflexivity.
    + unfold aret in E. injection E as <-. apply LFR_refl.
Qed.

Lemma CLI_have0 : forall s, 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 -> arr_len (is_lens s) = 320 ->
  is_have s = 0 -> CLI s.
Proof.
  intros s N D L H. unfold CLI. rewrite H.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact L|]. intros i Hi. lia.
Qed.

Definition QLL (D a b : Z) (y u : iw) : Prop :=
  is_mode (w_s y) = LENLENS /\ 257 <= is_nlen (w_s y) <= 286 /\ 1 <= is_ndist (w_s y) <= 30
  /\ arr_len (is_lens (w_s y)) = 320 /\ arr_len (is_codes (w_s y)) = 1444 /\ arr_len (is_work (w_s y)) = 288
  /\ RoomG D a b y u.

Lemma QLL_LFR : forall D a b y u y' u', QLL D a b y u -> LFR y y' -> LFR u u' -> QLL D a b y' u'.
Proof.
  intros D a b y u y' u' (Hm & N & Dn & L & Ac & Aw & Rm) (Fy & Ly & My) (Fu & _ & _).
  pose proof Fy as (_ & _ & _ & _ & A5 & A6 & N1 & D1 & _).
  unfold QLL. rewrite My, N1, D1, Ly, A5, A6.
  split; [exact Hm|]. split; [exact N|]. split; [exact Dn|]. split; [exact L|]. split; [exact Ac|].
  split; [exact Aw|]. exact (RoomG_FR D a b y u y' u' Rm Fy Fu).
Qed.

(* [14]                           (route P): the 1.4 LENLENS table update, distcode set with lencode (zlib 1.4
   inflate.c l.820); CODELENS's LENS-table update (ZHistCL clT1) is unchanged at 1.4 *)
Definition llT1 (s : inflate_state) tbl1 next1 lb1 work1 :=
  iset_work (iset_lenbits (iset_next (iset_lencode (iset_distcode (iset_codes s tbl1) (CDyn 0)) (CDyn 0)) next1)
    lb1) work1.

Theorem LockR_LENLENS_g : forall D fl, LockRD D (QLL D) fl (arm_LENLENS ivar_slow fl).
Proof.
  intros D fl. unfold arm_LENLENS.
  apply (LockRD_bind D _ (fun _ => QLL D)).
  { apply LockH_lenlens_while1. }
  { intros a b y u x y' u' Q R Ey Eu R'. destruct x.
    exact (QLL_LFR D a b y u y' u' Q (ll1_frame _ _ _ Ey) (ll1_frame _ _ _ Eu)). }
  intros _. apply (LockRD_bind D _ (fun _ => QLL D)).
  { apply LockH_lenlens_while2. }
  { intros a b y u x y' u' Q R Ey Eu R'. destruct x.
    exact (QLL_LFR D a b y u y' u' Q (ll2_frame _ _ _ Ey) (ll2_frame _ _ _ Eu)). }
  intros _. apply LockRD_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockRD_pre D _ _ _ (257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ arr_len (is_lens s) = 320
                          /\ arr_len (is_codes s) = 1444 /\ arr_len (is_work s) = 288)).
  { intros a b y u R ((_ & N & Dn & L & Ac & Aw & _) & Hus). subst s. rewrite (rh_s _ _ _ _ R) in N, Dn, L, Ac, Aw.
    exact (conj N (conj Dn (conj L (conj Ac Aw)))). }
  intros (N & Dn & L & Ac & Aw).
  pose proof (inflate_table_lengths CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) as LEN0. cbv zeta in LEN0.
  destruct (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s))
    as [[[[ret0 tbl0] next0] lb0] work0] eqn:IT0.
  cbn [fst snd] in LEN0. destruct LEN0 as (LT0 & LW0).
  cbv beta iota.
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = llT1 s tbl0 next0 lb0 work0)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' ((_ & _ & _ & _ & _ & _ & Rm) & Hus) R Ey Eu R'. unfold us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = llT1 s tbl0 next0 lb0 work0)).
  { apply LockH_set_ret. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | exact Hus]. }
  intros _. destruct (negb (ret0 =? 0)) eqn:ER0.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_go_bad. }
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = iset_have (llT1 s tbl0 next0 lb0 work0) 0)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. apply (LockRD_bind D _ (fun _ => QCL D)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold set_mode, us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    assert (Sy : w_s y = patch (iset_have (llT1 s tbl0 next0 lb0 work0) 0) (w_s y)).
    { rewrite <- Hus. exact (rh_s _ _ _ _ R). }
    unfold QCL. cbn [w_s wset_s].
    split; [reflexivity|].
    split; [rewrite Sy; apply CLI_have0; [exact N | exact Dn | exact L | reflexivity]|].
    split; [rewrite Sy; exact (eq_trans LT0 Ac)|].
    split; [rewrite Sy; exact (eq_trans LW0 Aw)|].
    exact Rm. }
  intros _. apply LockR_CODELENS_g.
Qed.

Definition QT0 (D a b : Z) (y u : iw) : Prop :=
  arr_len (is_lens (w_s y)) = 320 /\ arr_len (is_codes (w_s y)) = 1444 /\ arr_len (is_work (w_s y)) = 288
  /\ RoomG D a b y u.

Definition QTB (D a b : Z) (y u : iw) : Prop := is_mode (w_s y) = TABLE /\ QT0 D a b y u.

Theorem LockR_TABLE_g : forall D fl, LockRD D (QTB D) fl (arm_TABLE ivar_slow fl).
Proof.
  intros D fl. unfold arm_TABLE.
  apply (LockRD_bind D _ (fun _ => QT0 D)).
  { apply LockH_NEEDBITS. }
  { intros a b y u x y' u' (_ & L & Ac & Aw & Rm) R Ey Eu R'. unfold NEEDBITS in Ey, Eu.
    pose proof (needbits_frame _ _ _ _ _ Ey) as Fy. pose proof (needbits_frame _ _ _ _ _ Eu) as Fu.
    pose proof (RoomG_FR D a b y u y' u' Rm (FR_of_BFr _ _ Fy) (FR_of_BFr _ _ Fu)) as Rm'.
    destruct Fy as (Sy & _). unfold QT0. rewrite Sy. exact (conj L (conj Ac (conj Aw Rm'))). }
  intros _. apply (LockRD_bind D _ (fun v a b y u => QT0 D a b y u /\ 0 <= v < 32)).
  { apply LockH_BITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold BITS, gr in Ey, Eu. injection Ey as <- <-. injection Eu as _ <-.
    split; [exact Q|]. pose proof (BITSv_bound (ir_hold (w_r y)) 5 ltac:(lia)) as BV. change (2 ^ 5) with 32 in BV.
    exact BV. }
  intros v. apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Q & Hv) R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Q|].
    match goal with |- 257 <= is_nlen ?t <= 288 => assert (E : is_nlen t = v + 257) by reflexivity; rewrite E end.
    lia. }
  intros _. apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288)).
  { apply LockH_DROPBITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold DROPBITS, ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply (LockRD_bind D _ (fun v2 a b y u => (QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288) /\ 0 <= v2 < 32)).
  { apply LockH_BITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold BITS, gr in Ey, Eu. injection Ey as <- <-. injection Eu as _ <-.
    split; [exact Q|]. pose proof (BITSv_bound (ir_hold (w_r y)) 5 ltac:(lia)) as BV. change (2 ^ 5) with 32 in BV.
    exact BV. }
  intros v2.
  apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288 /\ 1 <= is_ndist (w_s y) <= 32)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' ((Q & HN) & Hv) R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Q|]. split; [exact HN|].
    match goal with |- 1 <= is_ndist ?t <= 32 => assert (E : is_ndist t = v2 + 1) by reflexivity; rewrite E end.
    lia. }
  intros _.
  apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288 /\ 1 <= is_ndist (w_s y) <= 32)).
  { apply LockH_DROPBITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold DROPBITS, ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _.
  apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288 /\ 1 <= is_ndist (w_s y) <= 32)).
  { apply LockH_BITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold BITS, gr in Ey, Eu. injection Ey as <- <-. injection Eu as _ <-.
    exact Q. }
  intros v3.
  apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288 /\ 1 <= is_ndist (w_s y) <= 32)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-. exact Q. }
  intros _.
  apply (LockRD_bind D _ (fun _ a b y u => QT0 D a b y u /\ 257 <= is_nlen (w_s y) <= 288 /\ 1 <= is_ndist (w_s y) <= 32)).
  { apply LockH_DROPBITS. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold DROPBITS, ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply LockRD_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockRD_pre D _ _ _ (arr_len (is_lens s) = 320 /\ arr_len (is_codes s) = 1444 /\ arr_len (is_work s) = 288
                          /\ 257 <= is_nlen s /\ 1 <= is_ndist s)).
  { intros a b y u R (((L & Ac & Aw & _) & HN & HD) & Hus). subst s. rewrite (rh_s _ _ _ _ R) in L, Ac, Aw, HN, HD.
    split; [exact L|]. split; [exact Ac|]. split; [exact Aw|]. split; [exact (proj1 HN) | exact (proj1 HD)]. }
  intros (L & Ac & Aw & HN & HD).
  destruct ((286 <? is_nlen s) || (30 <? is_ndist s)) eqn:OR.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_go_bad. }
  apply orb_false_iff in OR. destruct OR as (O1 & O2). apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = iset_have s 0)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (((_ & _ & _ & Rm) & _ & _) & Hus) R Ey Eu R'. unfold us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-. split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. apply (LockRD_bind D _ (fun _ => QLL D)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold set_mode, us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    assert (Sy : w_s y = patch (iset_have s 0) (w_s y)) by (rewrite <- Hus; exact (rh_s _ _ _ _ R)).
    unfold QLL. cbn [w_s wset_s].
    split; [reflexivity|].
    split; [rewrite Sy; split; [exact HN | exact O1]|].
    split; [rewrite Sy; split; [exact HD | exact O2]|].
    split; [rewrite Sy; exact L|]. split; [rewrite Sy; exact Ac|]. split; [rewrite Sy; exact Aw|]. exact Rm. }
  intros _. apply LockR_LENLENS_g.
Qed.

End RtBudS.
