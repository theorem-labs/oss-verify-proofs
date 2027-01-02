(*              (HNE-2 A7, the no-underflow model lemma, 2026-11-02): from a call's entry W1M st (icall_of_zcall zc)
   under UI st (+ zcall_ok zc, WCL st), the padded record (InflateInvC.wpad: 4 bytes in front of the input, next_in /
   next / in shifted by 4) keeps 4 <= ir_next at every state of inf_loop, so a walk over the padded record never reads
   below the call's own next_in.
   The padded record is the padding of a plain record that keeps pinv (binv, not pinvc's bcnt): pinv's LRNGq has
   0 <= ir_next, and InflateInvLoop.dispatch_ok keeps pinv arm by arm. LEN's fast path is InflateInvFastC.fast_ok, whose
   DEBT comes from binv at LEN: PEND at LEN is bits < lcons s hold, the held bits are a strict prefix of the next code,
   so inflate_fast hands back no more input than it read. InflatePad.sim_dispatch / inflate_fast_pad move each step
   across the padding.
   The arm-by-arm form for the walks: NU (the padded record is wpad of a pinv record) holds at the entry (nu_entry), is
   kept by each loop step (nu_dispatch), by LEN's fast path (nu_fast), and gives the bound (nu_next). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec
  InflateInvKit InflateInvApi InflateInvLoop InflateInvFastC InflateInvW InflateInvCall InflateInvC InflatePad.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the padded record is the padding of a plain record that keeps pinv (NI: the plain input's length) *)
Definition NU (NI NO WN TOT0 : Z) (w : iw) : Prop := exists w0, w = wpad w0 /\ pinv NI NO WN TOT0 w0.

(** the padding moves next by 4 *)
Lemma next_wpad : forall w, ir_next (w_r (wpad w)) = ir_next (w_r w) + 4.
Proof. reflexivity. Qed.

(** LRNGq's next range, on the padded record *)
Lemma lr_next_pad : forall NI NO WN TOT0 w, LRNGq NI NO WN TOT0 w -> 4 <= ir_next (w_r (wpad w)) <= NI + 4.
Proof.
  intros NI NO WN TOT0 [s c r] LR. apply LRNGq_R in LR. unfold RINV in LR. rewrite next_wpad. cbn [w_r]. lia.
Qed.

Lemma nu_next : forall NI NO WN TOT0 w, NU NI NO WN TOT0 w -> 4 <= ir_next (w_r w) <= NI + 4.
Proof. intros NI NO WN TOT0 w (w0 & -> & PI). exact (lr_next_pad NI NO WN TOT0 w0 (proj1 (proj2 PI))). Qed.

(** binv reads only the mode, hold and bits, which the padding keeps *)
Lemma nu_binv : forall NI NO WN TOT0 w, NU NI NO WN TOT0 w -> binv w.
Proof. intros NI NO WN TOT0 w (w0 & -> & PI). exact (proj1 (proj2 (proj2 (proj2 (proj2 PI))))). Qed.

(** the entry: UI (+ zcall_ok, WCL) gives pinv at W1M (InflateInvCall.ui_entry) *)
Theorem nu_entry : forall st zc, UI st -> zcall_ok zc -> WCL st ->
  NU (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window st)) (zs_total_out (zc_strm zc))
     (wpad (W1M st (icall_of_zcall zc))).
Proof. intros st zc U ZC WC. exists (W1M st (icall_of_zcall zc)). split; [reflexivity | exact (ui_entry st zc U ZC WC)]. Qed.

Section NU.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation NU := (NU NI NO WN TOT0).

  (** one loop step: a continuing step keeps NU, a leave / return keeps the bound *)
  Theorem nu_dispatch : forall w, NU w ->
    match dispatch iv flush w with
    | ARun _ w' => NU w'
    | ALeave w' => 4 <= ir_next (w_r w') <= NI + 4
    | ARet _ w' => 4 <= ir_next (w_r w') <= NI + 4
    end.
  Proof.
    intros w (w0 & -> & PI).
    pose proof (sim_dispatch iv flush w0) as D.
    pose proof (proj2 (dispatch_ok iv flush NI NO WN TOT0 NI32 NO32 w0 PI)) as A.
    destruct (dispatch iv flush (wpad w0)) as [u1 w1|w1|rc1 w1]; destruct (dispatch iv flush w0) as [u2 w2|w2|rc2 w2];
      cbn [ares_R] in D; try contradiction; cbn [apost] in A.
    - destruct D as [_ ->]. exists w2. split; [reflexivity | exact (proj1 A)].
    - subst w1. exact (lr_next_pad NI NO WN TOT0 w2 (proj1 A)).
    - (* s1 (            ) 2026-11-12, zlib 1.4 [14]: InflatePad's ares_R allows the need-dictionary return to differ in
         total_in (tin_set); the registers, and so next, are the padded ones either way *)
      (* s1 2026-11-12 (PADC route B): ares_R is exact now, the return's record is wpad (dret rc w2) *)
      destruct D as [_ E]. rewrite E, next_wpad, dret_r, <- next_wpad. exact (lr_next_pad NI NO WN TOT0 w2 (proj1 A)).
  Qed.

  (** every state the loop's steps reach from a NU record is NU, so it has 4 <= next *)
  Inductive reach (w0 : iw) : iw -> Prop :=
  | reach_0 : reach w0 w0
  | reach_S : forall w u w', reach w0 w -> dispatch iv flush w = ARun u w' -> reach w0 w'.

  Theorem nu_reach : forall w0 w, NU w0 -> reach w0 w -> NU w.
  Proof.
    intros w0 w H R. induction R as [|w u w' R IH E]; [exact H|].
    pose proof (nu_dispatch w IH) as X. rewrite E in X. exact X.
  Qed.

  (** the loop's last state *)
  Theorem nu_loop_exit : forall w, NU w -> 4 <= ir_next (w_r (snd (inf_loop iv flush w))) <= NI + 4.
  Proof.
    (* s1 (zlib 1.4 [14]): inf_loop_pad_ex (the padded loop's last record is the plain one's, padded, up to total_in) *)
    intros w (w0 & -> & PI). destruct (inf_loop_pad_ex iv flush w0) as (tq & EQ0 & _). rewrite EQ0. cbn [snd].
    pose proof (inf_loop_exit iv flush NI NO WN TOT0 NI32 NO32 w0 PI) as X. cbv zeta in X.
    exact (lr_next_pad NI NO WN TOT0 _ (proj1 X)).
  Qed.

  (** LEN's DEBT from pinv (binv at LEN; InflateInvArms4.P_LEN's own derivation) *)
  Lemma debt_LEN : forall w, pinv NI NO WN TOT0 w -> is_mode (w_s w) = LEN -> DEBT w.
  Proof.
    intros w PI Hm.
    dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    destruct (len_tab _ SIr eq_refl) as (extL & TL & HextL). cbn [is_codes is_lencode is_lenbits] in TL, HextL.
    destruct (tab_ok_root _ _ _ _ TL) as (Rl1 & Rl2 & Rl3).
    pose proof (len_rep _ SIr eq_refl) as LREP. cbn [is_codes is_lencode is_lenbits] in LREP.
    binv_use. destruct BI as [B8 | BP].
    - apply (DEBT_small _ _ _ extL); [| cbn [ir_next]; lia | cbn [ir_bits]; exact B8].
      apply (tab_ok_ext LENS (fun i => cat f_codes f_lencode i)); [intros i Hi; rewrite code_at_cat; reflexivity | exact TL].
    - unfold DEBT. cbn [w_s w_r ir_bits ir_hold ir_next]. intros h' Hh' M.
      match goal with |- context [lcons ?S h'] => enough (G : r_bits < lcons S h') by lia end.
      apply (lcons_pending (cat f_codes f_lencode) f_lenbits extL LREP TL _ r_hold r_bits h');
        [intros; rewrite code_at_cat; reflexivity | reflexivity | lia | lia | exact M | exact BP].
  Qed.

  (** LEN's fast path keeps NU: inflate_fast hands back no more than it read *)
  Theorem nu_fast : forall w, NU w -> is_mode (w_s w) = LEN -> fastcond iv (w_r w) = true ->
    NU (LOAD (inflate_fast (RESTORE w))).
  Proof.
    intros w (w0 & -> & PI) Hm FC.
    change (is_mode (w_s w0) = LEN) in Hm. change (fastcond iv (w_r w0) = true) in FC.
    assert (ER : RESTORE (wpad w0) = wpad (RESTORE w0))
      by (destruct w0 as [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    assert (EL : forall w1, LOAD (wpad w1) = wpad (LOAD w1))
      by (intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    rewrite ER, inflate_fast_pad, EL. exists (LOAD (inflate_fast (RESTORE w0))). split; [reflexivity|].
    exact (proj1 (proj2 (fast_ok iv NI NO WN TOT0 NO32 w0 PI Hm FC (debt_LEN w0 PI Hm)))).
  Qed.

  Corollary nu_fast_next : forall w, NU w -> is_mode (w_s w) = LEN -> fastcond iv (w_r w) = true ->
    4 <= ir_next (w_r (LOAD (inflate_fast (RESTORE w)))) <= NI + 4.
  Proof. intros w H Hm FC. exact (nu_next NI NO WN TOT0 _ (nu_fast w H Hm FC)). Qed.
End NU.

(** A7 as stated (pc-inflate 17:17Z item 4): from a call's entry under UI, every state the loop's steps reach, and the
    loop's last state, keep 4 <= next in the padded record *)
Theorem no_underflow : forall iv flush st zc, UI st -> zcall_ok zc -> WCL st ->
  let w0 := wpad (W1M st (icall_of_zcall zc)) in
  (forall w, reach iv flush w0 w -> 4 <= ir_next (w_r w))
  /\ 4 <= ir_next (w_r (snd (inf_loop iv flush w0))).
Proof.
  intros iv flush st zc U ZC WC w0.
  pose proof (zcall_NI zc ZC) as NI32. pose proof (zcall_NO zc ZC) as NO32.
  pose proof (nu_entry st zc U ZC WC) as H0. fold w0 in H0.
  split.
  - intros w R. exact (proj1 (nu_next _ _ _ _ _ (nu_reach iv flush _ _ _ _ NI32 NO32 w0 w H0 R))).
  - exact (proj1 (nu_loop_exit iv flush _ _ _ _ NI32 NO32 w0 H0)).
Qed.
