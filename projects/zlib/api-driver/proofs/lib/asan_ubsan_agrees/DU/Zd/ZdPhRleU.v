(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 4): deflate_rle
   and deflate_huff. Neither inserts a position: a pass moves strstart forward by n (the run's length, or 1 for a
   literal) and takes n off lookahead, so strstart + lookahead stays and the three bounds of ZdPhFwU.KH hold for
   the same set of positions; insert is not written in a pass. At the loop's end both store insert := 0 with
   lookahead = 0. fill_window's part is ZdPhFwU.fill_window_ph3 and the lead's DeflPendFwPost.fill_window_q; the
   model invariant of each loop state comes from the spine (DeflInvRle.rtrip_run / rloop_run, DeflInvHuff.htrip_run /
   hloop_run).
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw DeflFastModel DeflRleModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflRoom DeflInvTfb DeflInvFbo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFast DeflInvRle DeflInvHuff.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdPhFwU ZdPhFastU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** a state that is n bytes further on, with the hash as it was *)

Lemma khk_fq : forall a b, fq a = fq b -> khk a = khk b.
Proof.
  intros a b F. destruct (fq_eqs _ _ F) as (T1 & T2 & T3 & T4 & _). unfold khk. rewrite T1, T2, T3, T4. reflexivity.
Qed.

Lemma fq_set_ml : forall s v, fq (set_match_length s v) = fq s.
Proof. intros [] v; reflexivity. Qed.

Lemma adv_k : forall s r n, PH3 s -> FWQ s -> khk r = khk s -> 0 <= n ->
  ds_strstart r = ds_strstart s + n -> ds_lookahead r = ds_lookahead s - n -> ds_insert r = ds_insert s ->
  PH3 r /\ FWQ r.
Proof.
  intros s r n (Ins & K) Q HK Hn R1 R2 R3. unfold KH in K. split.
  - exists Ins. apply (KH_of_KX Ins _ _ _ s r K HK); [rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia].
  - apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3].
Qed.

(** a literal: one byte *)
Lemma lit_core_k : forall s, PH3 s -> FWQ s -> PH3 (fst (lit_core s)) /\ FWQ (fst (lit_core s)).
Proof.
  intros s P Q. unfold lit_core.
  pose proof (fq_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as FT.
  destruct (tr_tally_lit s (arr_get (ds_window s) (ds_strstart s))) as [t bf]. cbn [fst] in FT |- *.
  destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & _).
  apply (adv_k s _ 1 P Q); [| lia | | |].
  - unfold khk. dsr. rewrite T1, T2, T3, T4. reflexivity.
  - dsr. rewrite T5. reflexivity.
  - dsr. rewrite T6. reflexivity.
  - dsr. exact T7.
Qed.

(** a run: match_length bytes *)
Lemma rtally_out_k : forall s, 0 <= ds_match_length s -> PH3 s -> FWQ s -> PH3 (rtally_out s) /\ FWQ (rtally_out s).
Proof.
  intros s Hm P Q. unfold rtally_out, rtally_core.
  pose proof (fq_tally_dist s 1 (ds_match_length s - MIN_MATCH)) as FT.
  (* the tally's result as a variable: no conversion ever opens tr_tally_dist *)
  destruct (tr_tally_dist s 1 (ds_match_length s - MIN_MATCH)) as [t bf]. cbn [fst] in FT |- *.
  destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & _).
  apply (adv_k s _ (ds_match_length s) P Q); [| exact Hm | | |].
  - unfold khk. dsr. rewrite T1, T2, T3, T4. reflexivity.
  - dsr. reflexivity.
  - dsr. reflexivity.
  - dsr. exact T7.
Qed.

Lemma after_tally_k : forall r bf, PH3 r -> FWQ r -> PH3 (fst (after_tally r bf)) /\ FWQ (fst (after_tally r bf)).
Proof.
  intros r bf P Q. pose proof (fq_after_tally r bf) as FA.
  split; [exact (PH3_fq _ _ FA P) | exact (FWQ_fq _ _ FA Q)].
Qed.

Lemma set_ml_k : forall s v, PH3 s -> FWQ s -> PH3 (set_match_length s v) /\ FWQ (set_match_length s v).
Proof.
  intros s v P Q. pose proof (fq_set_ml s v) as F.
  split; [exact (PH3_fq _ _ F P) | exact (FWQ_fq _ _ F Q)].
Qed.

(* ===================================================================== *)
(** ** the pass bodies *)

Lemma hbody_k : forall s, PH3 s -> FWQ s ->
  PH3 (fst (DeflInvHuff.hbody s)) /\ FWQ (fst (DeflInvHuff.hbody s)).
Proof.
  intros s P Q. unfold DeflInvHuff.hbody.
  destruct (set_ml_k s 0 P Q) as [P0 Q0].
  destruct (lit_core_k _ P0 Q0) as [P1 Q1].
  destruct (lit_core (set_match_length s 0)) as [s1 b]. cbn [fst] in P1, Q1.
  exact (after_tally_k s1 b P1 Q1).
Qed.

Lemma rbody_k : forall s, 0 <= ds_lookahead s -> PH3 s -> FWQ s ->
  PH3 (fst (rbody_spec s)) /\ FWQ (fst (rbody_spec s)).
Proof.
  intros s L0 P Q. unfold rbody_spec.
  destruct (DeflInvRle.rscan_shape s L0) as (v & EV & Hv & _).
  rewrite EV.
  destruct (set_ml_k s v P Q) as [P2 Q2].
  set (s2 := set_match_length s v) in *.
  assert (M2 : ds_match_length s2 = v) by reflexivity.
  unfold rdispatch.
  destruct (Z.leb_spec MIN_MATCH (ds_match_length s2)) as [Hm|Hm].
  - destruct (rtally_out_k s2 ltac:(rewrite M2; lia) P2 Q2) as [P3 Q3].
    exact (after_tally_k _ _ P3 Q3).
  - destruct (lit_core_k s2 P2 Q2) as [P3 Q3].
    exact (after_tally_k _ _ P3 Q3).
Qed.

(* ===================================================================== *)
(** ** one pass, the loop, deflate_rle / deflate_huff: the model invariant of every loop state from the spine *)
Section RLEK.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (** fill_window from a loop state: the two facts and the filled state's sizes *)
  Lemma fill_k : forall s, DRUN 3 0 true s -> ds_lookahead s < MIN_LOOKAHEAD -> PH3 s -> FWQ s ->
    PH3 (fill_window s) /\ FWQ (fill_window s) /\ 0 <= ds_lookahead (fill_window s).
  Proof.
    intros s D Hl P Q.
    destruct (ZdPhFastU.drun_wf ws hs PBL ILEN OCAP tot0 3 true s ltac:(lia) D) as (WF & POW & Hhm & Hih).
    pose proof (fill_window_ph3 ws hs s WF Hl Hhm Hih POW P) as P1.
    pose proof (fill_window_q ws hs s WF Hl Hhm Hih POW Q) as Q1.
    assert (Wd : dwin 3 true ws hs ILEN s) by (eapply DeflInvFast.drun_dwin; exact D).
    pose proof (fw_run _ _ _ _ _ _ Wd Hl) as FR. cbv zeta in FR. destruct FR as (W1 & Z1 & LE1 & _).
    pose proof (wf_look _ _ _ WF) as L0.
    split; [exact P1 | split; [exact Q1 | lia]].
  Qed.

  Lemma rtrip_k : forall s, DRUN 3 0 true s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_rle_body s flush)) /\ FWQ (fst (deflate_rle_body s flush)).
  Proof.
    intros s D P Q.
    destruct (ZdPhFastU.drun_wf ws hs PBL ILEN OCAP tot0 3 true s ltac:(lia) D) as (WF & _).
    pose proof (wf_look _ _ _ WF) as L0.
    rewrite deflate_rle_body_eq.
    destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [Hl|Hl].
    - assert (Hl' : ds_lookahead s < MIN_LOOKAHEAD) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia).
      destruct (fill_k s D Hl' P Q) as (P1 & Q1 & L1).
      cbv zeta.
      set (s1 := fill_window s) in *.
      destruct ((ds_lookahead s1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)); [cbn [fst]; split; assumption|].
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [cbn [fst]; split; assumption|].
      exact (rbody_k s1 L1 P1 Q1).
    - exact (rbody_k s ltac:(lia) P Q).
  Qed.

  Lemma htrip_k : forall s, DRUN 3 0 true s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_huff_body s flush)) /\ FWQ (fst (deflate_huff_body s flush)).
  Proof.
    intros s D P Q.
    rewrite DeflInvHuff.deflate_huff_body_eq.
    destruct (Z.eqb_spec (ds_lookahead s) 0) as [Hl|Hl].
    - assert (Hl' : ds_lookahead s < MIN_LOOKAHEAD) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
      destruct (fill_k s D Hl' P Q) as (P1 & Q1 & L1).
      cbv zeta.
      set (s1 := fill_window s) in *.
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0];
        [destruct (flush =? Z_NO_FLUSH); cbn [fst]; split; assumption|].
      exact (hbody_k s1 P1 Q1).
    - exact (hbody_k s P Q).
  Qed.

  Lemma rloop_k : forall n s, DRUN 3 0 true s -> ~ lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_rle_loop n s flush)) /\ FWQ (fst (deflate_rle_loop n s flush)).
  Proof.
    induction n as [|n IH]; intros s D NLZ HM P Q.
    { cbn [deflate_rle_loop fst]. split; assumption. }
    rewrite deflate_rle_loop_step.
    first [ pose proof (DeflInvRle.rtrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush s D NLZ) as [_ TP]
          | pose proof (DeflInvRle.rtrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D NLZ) as [_ TP] ].
    pose proof (rtrip_k s D P Q) as [P1 Q1].
    destruct (deflate_rle_body s flush) as [s1 o]. cbn [fst] in P1, Q1.
    destruct TP as [[EL ES] TP].
    destruct o as [| |bs]; cbn [fst]; [| split; assumption | split; assumption].
    destruct TP as [D1 M1].
    apply (IH s1 D1); [unfold lz_strat; rewrite ES; exact NLZ
                      | rewrite Nat2Z.inj_succ in HM; lia | exact P1 | exact Q1].
  Qed.

  Lemma hloop_k : forall n s, DRUN 3 0 true s -> ~ lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_huff_loop n s flush)) /\ FWQ (fst (deflate_huff_loop n s flush)).
  Proof.
    induction n as [|n IH]; intros s D NLZ HM P Q.
    { cbn [deflate_huff_loop fst]. split; assumption. }
    rewrite DeflInvHuff.deflate_huff_loop_step.
    first [ pose proof (DeflInvHuff.htrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush s D NLZ) as [_ TP]
          | pose proof (DeflInvHuff.htrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D NLZ) as [_ TP] ].
    pose proof (htrip_k s D P Q) as [P1 Q1].
    destruct (deflate_huff_body s flush) as [s1 o]. cbn [fst] in P1, Q1.
    destruct TP as [[EL ES] TP].
    destruct o as [| |bs]; cbn [fst]; [| split; assumption | split; assumption].
    destruct TP as [D1 M1].
    apply (IH s1 D1); [unfold lz_strat; rewrite ES; exact NLZ
                      | rewrite Nat2Z.inj_succ in HM; lia | exact P1 | exact Q1].
  Qed.

  (** the loop broke with lookahead = 0: insert := 0, then the tail *)
  Lemma tail0_k : forall s1, ds_lookahead s1 = 0 -> PH3 s1 -> FWQ s1 ->
    PH3 (fst (deflate_tail (set_insert s1 0) flush)) /\ FWQ (fst (deflate_tail (set_insert s1 0) flush)).
  Proof.
    intros s1 L1 P1 Q1.
    assert (P2 : PH3 (set_insert s1 0)).
    { destruct P1 as (Ins & HC & HB & HE). exists Ins.
      assert (X0 : forall p, Ins p -> 0 <= p < ds_strstart s1) by exact (proj1 HC).
      unfold KH, KX. dsr. split; [exact HC | split; [| exact HE]].
      intros p Hp. pose proof (X0 p Hp) as B0. lia. }
    assert (Q2 : FWQ (set_insert s1 0)).
    { unfold FWQ. left. dsr. rewrite L1. unfold MIN_MATCH. lia. }
    pose proof (fq_deflate_tail (set_insert s1 0) flush) as FT.
    split; [exact (PH3_fq _ _ FT P2) | exact (FWQ_fq _ _ FT Q2)].
  Qed.

  Lemma lzm_fuel : forall s, DRUN 3 0 true s -> DeflInvFast.lzm s < Z.of_nat (lz_fuel s).
  Proof.
    intros s D. pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
    rewrite Z2Nat.id by lia. lia.
  Qed.

  (** deflate_rle keeps the three-bound fact and FWQ *)
  Theorem rle_k : forall s, DRUN 3 0 true s -> ~ lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_rle s flush)) /\ FWQ (fst (deflate_rle s flush)).
  Proof.
    intros s D NLZ P Q. unfold deflate_rle.
    pose proof (lzm_fuel s D) as HM.
    pose proof (rloop_k (lz_fuel s) s D NLZ HM P Q) as [P1 Q1].
    first [ pose proof (DeflInvRle.rloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush (lz_fuel s) s D NLZ HM)
              as [_ LP]
          | pose proof (DeflInvRle.rloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s) s D NLZ HM)
              as [_ LP] ].
    destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst] in P1, Q1.
    destruct LP as (EL & ES & LP).
    destruct r as [bs|]; [cbn [fst]; split; assumption|].
    destruct LP as (D1 & L1 & NF).
    cbv zeta. exact (tail0_k s1 L1 P1 Q1).
  Qed.

  (** deflate_huff keeps the three-bound fact and FWQ *)
  Theorem huff_k : forall s, DRUN 3 0 true s -> ~ lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_huff s flush)) /\ FWQ (fst (deflate_huff s flush)).
  Proof.
    intros s D NLZ P Q. unfold deflate_huff.
    pose proof (lzm_fuel s D) as HM.
    pose proof (hloop_k (lz_fuel s) s D NLZ HM P Q) as [P1 Q1].
    first [ pose proof (DeflInvHuff.hloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush (lz_fuel s) s D NLZ HM)
              as [_ LP]
          | pose proof (DeflInvHuff.hloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s) s D NLZ HM)
              as [_ LP] ].
    destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst] in P1, Q1.
    destruct LP as (EL & ES & LP).
    destruct r as [bs|]; [cbn [fst]; split; assumption|].
    destruct LP as (D1 & L1 & NF).
    cbv zeta. exact (tail0_k s1 L1 P1 Q1).
  Qed.
End RLEK.
