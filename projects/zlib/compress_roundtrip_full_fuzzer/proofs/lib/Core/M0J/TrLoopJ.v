(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(* unit-d           , M0 inflate / route (A) phase (c): the decode loop over the invariant the call entry can give.
   spec/zmodel's invariant holds of the PADDED translated record (InflateInvC.pinvc of InflateInvC.wpad: its
   bit-count clause needs the 4 bytes in front; InfcCall.entryc), and spec/zmodel's dispatch commutes with the padding
   (InflatePad.sim_dispatch). W5's two loop invariants ride along: RefInflateSafeD.WINV (the canonical check) and
   RefInflateEqB.BK (mode <> MEM). JB is kept by every running step, gives TrCheck.chk_ok at CHECK, and its exit
   form JL holds of the state the loop leaves with; JL is what the leave needs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrLoop
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrCheck Core.M0J.TrDisp2 Core.M0J.TrLoopI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefInflateEqB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflatePad.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

(** generic: what a loop's answer satisfies when the step keeps an invariant and every exit satisfies Q *)
Lemma iterK_pos_post : forall {A B} (I : A -> Prop) (Q : B -> Prop) (step : A -> A + B),
  (forall a, I a -> match step a with inl a1 => I a1 | inr b => Q b end) ->
  forall p a, I a -> match ubsan_halts.Z.ZIface.iterK_pos p step a with inl a1 => I a1 | inr b => Q b end.
Proof.
  intros A B I Q step HS. induction p as [p IH|p IH|]; intros a Ha; cbn [ubsan_halts.Z.ZIface.iterK_pos].
  - pose proof (HS a Ha) as H1. destruct (step a) as [a1|b]; [|exact H1].
    pose proof (IH a1 H1) as H2. destruct (ubsan_halts.Z.ZIface.iterK_pos p step a1) as [a2|b]; [exact (IH a2 H2) |
      exact H2].
  - pose proof (IH a Ha) as H1. destruct (ubsan_halts.Z.ZIface.iterK_pos p step a) as [a1|b]; [exact (IH a1 H1) | exact
    H1].
  - exact (HS a Ha).
Qed.

Lemma iterZ_post : forall {A B} (I : A -> Prop) (Q : B -> Prop) (step : A -> A + B) (dflt : A -> B),
  (forall a, I a -> match step a with inl a1 => I a1 | inr b => Q b end) -> (forall a, I a -> Q (dflt a)) ->
  forall n a, I a -> Q (ubsan_halts.Z.ZIface.iterZ n step dflt a).
Proof.
  intros A B I Q step dflt HS HD n a Ha. unfold ubsan_halts.Z.ZIface.iterZ. destruct n as [|p|p]; [exact (HD a Ha)|
    |exact (HD a Ha)].
  pose proof (iterK_pos_post I Q step HS p a Ha) as H. destruct (ubsan_halts.Z.ZIface.iterK_pos p step a) as [a1|b];
    [exact (HD a1 H) | exact H].
Qed.

(** W5's MF gives the canonical check past DICT, MEM aside *)
Lemma MF_canon : forall m s h b, ubsan_halts.Z.RefInflateSafeD.MF m s h b -> ubsan_halts.Z.InflateState.DICT < m -> m <>
  ubsan_halts.Z.InflateState.MEM -> ubsan_halts.Z.InflateState.is_flags s = 0 ->
  ubsan_halts.Z.AdlerModel.adler_canon (ubsan_halts.Z.InflateState.is_check s).
Proof.
  intros m s h b H HD HM F. unfold ubsan_halts.Z.RefInflateSafeD.MF in H.
  assert (N : forall K, K <= ubsan_halts.Z.InflateState.DICT -> (m =? K) = false) by (intros K HK; apply Z.eqb_neq;
    lia).
  rewrite (N ubsan_halts.Z.InflateState.HEAD), (N ubsan_halts.Z.InflateState.FLAGS), (N
    ubsan_halts.Z.InflateState.TIME), (N ubsan_halts.Z.InflateState.OS), (N ubsan_halts.Z.InflateState.EXLEN), (N
    ubsan_halts.Z.InflateState.EXTRA), (N ubsan_halts.Z.InflateState.NAME), (N ubsan_halts.Z.InflateState.COMMENT),
    (N ubsan_halts.Z.InflateState.HCRC), (N ubsan_halts.Z.InflateState.DICTID), (N ubsan_halts.Z.InflateState.DICT) in H
    by (unfold ubsan_halts.Z.InflateState.HEAD, ubsan_halts.Z.InflateState.FLAGS, ubsan_halts.Z.InflateState.TIME,
      ubsan_halts.Z.InflateState.OS, ubsan_halts.Z.InflateState.EXLEN, ubsan_halts.Z.InflateState.EXTRA,
      ubsan_halts.Z.InflateState.NAME, ubsan_halts.Z.InflateState.COMMENT, ubsan_halts.Z.InflateState.HCRC,
      ubsan_halts.Z.InflateState.DICTID, ubsan_halts.Z.InflateState.DICT; lia).
  rewrite (proj2 (Z.eqb_neq m ubsan_halts.Z.InflateState.MEM) HM) in H. cbn [orb] in H.
  repeat match type of H with
  | (if ?c then _ else _) => destruct c
  end;
  first [ exact (proj2 H F) | exact (proj2 (proj1 H) F) | exact (H F) | contradiction ].
Qed.

(** spec/zmodel's dispatch at a padded record is the padding of its answer *)
Definition padR (x : ubsan_halts.ZlibSpec.zmodel.InflateState.ares unit) : ubsan_halts.ZlibSpec.zmodel.InflateState.ares
  unit :=
  match x with ubsan_halts.ZlibSpec.zmodel.InflateState.ARun u w => ubsan_halts.ZlibSpec.zmodel.InflateState.ARun u
    (Core.ZlibSpec.zmodel.InflateInvC.wpad w) | ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w =>
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (Core.ZlibSpec.zmodel.InflateInvC.wpad w) |
    ubsan_halts.ZlibSpec.zmodel.InflateState.ARet rc w => ubsan_halts.ZlibSpec.zmodel.InflateState.ARet rc
    (Core.ZlibSpec.zmodel.InflateInvC.wpad w) end.

(* [14]                            at zlib 1.4 a return from dispatch may differ from the padding in total_in (the DICT
   arm writes it), so the equation is stated for the running and leaving answers, the two this file reads. *)
Lemma dispatch_pad : forall iv flush x, (forall rc w', ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch iv flush x <>
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARet rc w') ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch iv flush (Core.ZlibSpec.zmodel.InflateInvC.wpad x) = padR
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch iv flush x).
Proof.
  intros iv flush x NR. pose proof (InflatePad.sim_dispatch iv flush x) as D.
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch iv flush (Core.ZlibSpec.zmodel.InflateInvC.wpad x)) as [u1
    w1|w1|rc1 w1]; destruct (ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch iv flush x) as [u2 w2|w2|rc2 w2];
    cbn [InflatePad.ares_R] in D; try contradiction; cbn [padR].
  - destruct D as [-> ->]. destruct u2. reflexivity.
  - subst w1. reflexivity.
  - exfalso. exact (NR rc2 w2 eq_refl).
Qed.

Section LoopJ.
  Variables (flush NI NO WN TOT0 NOb TOTb : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.

  Definition JB (w : ubsan_halts.Z.InflateState.iw) : Prop :=
    ubsan_halts.Z.RefInflateSafeD.WINV w /\ Core.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0
      (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW w)) /\ ubsan_halts.Z.RefInflateEqB.BK NOb TOTb w.
  Definition JL (w : ubsan_halts.Z.InflateState.iw) : Prop :=
    ubsan_halts.Z.RefInflateSafeD.WINV w /\ ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) <>
      ubsan_halts.Z.InflateState.MEM /\ ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0
      (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW w))
    /\ ubsan_halts.ZlibSpec.zmodel.InflateInv.WCLX (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW w)).

  (** the register and output facts of the padded LRNGq, on the Z/ record *)
  Lemma lrng_facts : forall s c r, ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0
    (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW (ubsan_halts.Z.InflateState.mkW s c r))) ->
    0 <= ubsan_halts.Z.InflateState.ir_put r /\ 0 <= ubsan_halts.Z.InflateState.ir_left r /\
      ubsan_halts.Z.InflateState.ir_put r + ubsan_halts.Z.InflateState.ir_left r = NO
    /\ ubsan_halts.Z.InflateState.ir_left r <= ubsan_halts.Z.InflateState.ir_out r <= NO /\
      ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r <= ubsan_halts.Z.InflateState.ir_put r
    /\ (forall i, 0 <= i < NO -> 0 <= ubsan_halts.Z.ZIface.arr_get (ubsan_halts.Z.InflateState.ic_outbuf c) i < 256).
  Proof.
    intros s c r HL. unfold ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq in HL. cbv zeta in HL.
    destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HP0 & HL0 & HPL & _ & HLO & HOP
                    & _ & _ & _ & HOB & _).
    split; [exact HP0|]. split; [exact HL0|]. split; [exact HPL|]. split; [exact HLO|]. split; [exact HOP|]. exact HOB.
  Qed.

  Lemma chk_of : forall s c r, ubsan_halts.Z.RefInflateSafeD.MF (ubsan_halts.Z.InflateState.is_mode s) s
    (ubsan_halts.Z.InflateState.ir_hold r) (ubsan_halts.Z.InflateState.ir_bits r) ->
    ubsan_halts.ZlibSpec.zmodel.InflateInv.LRNGq NI NO WN TOT0 (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW
      (ubsan_halts.Z.InflateState.mkW s c r))) ->
    ubsan_halts.Z.InflateState.DICT < ubsan_halts.Z.InflateState.is_mode s -> ubsan_halts.Z.InflateState.is_mode s <>
      ubsan_halts.Z.InflateState.MEM ->
    ubsan_halts.Z.InflateState.is_flags s <> 0 \/ (ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon
      (ubsan_halts.Z.InflateState.is_check s) /\ Forall (fun x => 0 <= x < 256) (chk_slice
      (ubsan_halts.Z.InflateState.mkW s c r))).
  Proof using NI NO WN TOT0 NO32.
    intros s c r HMF HL HD HM. destruct (lrng_facts s c r HL) as (P0 & L0 & PL & LO & OP & OB).
    destruct (Z.eq_dec (ubsan_halts.Z.InflateState.is_flags s) 0) as [F|F]; [right | left; exact F].
    split; [exact (MF_canon _ s _ _ HMF HD HM F) |].
    unfold chk_slice. cbn [ubsan_halts.Z.InflateState.w_r ubsan_halts.Z.InflateState.w_c]. cbv zeta.
    assert (D : 0 <= ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r < 2 ^ 32) by lia.
    rewrite (wrap32_small _ D). unfold ubsan_halts.Z.ZIface.arr_slice.
    apply fa_slice_nat. intros i Hi. rewrite Z2Nat.id in Hi by lia. exact (OB i ltac:(lia)).
  Qed.

  Lemma JB_chk : forall w, JB w -> ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) =
    ubsan_halts.Z.InflateState.CHECK -> chk_ok w.
  Proof.
    intros [s c r] (HW & HP & HB) E. cbn [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c
      ubsan_halts.Z.InflateState.w_r] in E.
    unfold ubsan_halts.Z.RefInflateSafeD.WINV in HW. cbn [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c
      ubsan_halts.Z.InflateState.w_r] in HW. cbv zeta in HW. destruct HW as (_ & _ & HMF & _).
    destruct HP as (_ & HL & _). unfold chk_ok. cbn [ubsan_halts.Z.InflateState.w_s].
    apply (chk_of s c r HMF HL); rewrite E; [unfold ubsan_halts.Z.InflateState.DICT, ubsan_halts.Z.InflateState.CHECK;
      lia | unfold ubsan_halts.Z.InflateState.MEM, ubsan_halts.Z.InflateState.CHECK; lia].
  Qed.

  Lemma tr_dispatch_J : forall w, JB w ->
    trAR idu (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush w) =
      ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush (trW w).
  Proof.
    intros w HJ. rewrite <- tr_ivar_ref. apply tr_dispatch. intros E. exact (JB_chk w HJ E).
  Qed.

  (** the padded spec answer at a Z/ step *)
  Lemma spec_pad_step : forall w, JB w -> (forall rc w', ubsan_halts.Z.InflateArms.dispatch
    ubsan_halts.Z.InflateState.ivar_ref flush w <> ubsan_halts.Z.InflateState.ARet rc w') ->
    ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush
      (Core.ZlibSpec.zmodel.InflateInvC.wpad (trW w)) = padR (trAR idu (ubsan_halts.Z.InflateArms.dispatch
      ubsan_halts.Z.InflateState.ivar_ref flush w)).
  Proof.
    intros w HJ NR. rewrite (tr_dispatch_J w HJ). apply dispatch_pad. rewrite <- (tr_dispatch_J w HJ).
    intros rc w' E. destruct (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush w) as [u1
      w1|w1|rc1 w1]; cbn [trAR] in E; try discriminate E.
    exact (NR rc1 w1 eq_refl).
  Qed.

  Lemma JB_step : forall w u w1, JB w -> ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush w
    = ubsan_halts.Z.InflateState.ARun u w1 -> JB w1.
  Proof.
    intros w u w1 HJ E. pose proof HJ as (HW & HP & HB). split; [| split].
    - destruct w as [s c r]. pose proof (ubsan_halts.Z.RefInflateSafeS1.dispatch_safe flush
      (ubsan_halts.Z.InflateState.mkW s c r) s c r HW (Z.le_refl _)) as D.
      rewrite E in D. destruct D as [D _]. exact D.
    - pose proof (Core.ZlibSpec.zmodel.InfcLoop.dispatch_okc ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush NI
      NO WN TOT0 NI32 NO32 _ HP) as [_ A].
      rewrite (spec_pad_step w HJ ltac:(intros ? ?; rewrite E; discriminate)), E in A.
      cbn [trAR padR Core.ZlibSpec.zmodel.InflateInvC.apostc] in A. destruct A as [A _]. exact A.
    - destruct w as [s c r]. pose proof (ubsan_halts.Z.RefInflateEqB.dispatch_bk NOb TOTb flush s c r HW HB) as D.
      rewrite E in D. exact D.
  Qed.

  Lemma JB_leave : forall w w1, JB w -> ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush w =
    ubsan_halts.Z.InflateState.ALeave w1 -> JL w1.
  Proof.
    intros w w1 HJ E. pose proof HJ as (HW & HP & HB).
    assert (W1 : ubsan_halts.Z.RefInflateSafeD.WINV w1).
    { destruct w as [s c r]. pose proof (ubsan_halts.Z.RefInflateSafeS1.dispatch_safe flush
      (ubsan_halts.Z.InflateState.mkW s c r) s c r HW (Z.le_refl _)) as D.
      rewrite E in D. exact D. }
    assert (B1 : ubsan_halts.Z.RefInflateEqB.BK NOb TOTb w1).
    { destruct w as [s c r]. pose proof (ubsan_halts.Z.RefInflateEqB.dispatch_bk NOb TOTb flush s c r HW HB) as D.
      rewrite E in D. exact D. }
    pose proof (Core.ZlibSpec.zmodel.InfcLoop.dispatch_okc ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush NI NO
      WN TOT0 NI32 NO32 _ HP) as [_ A].
    rewrite (spec_pad_step w HJ ltac:(intros ? ?; rewrite E; discriminate)), E in A.
    cbn [trAR padR Core.ZlibSpec.zmodel.InflateInvC.apostc] in A. destruct A as (A1 & _ & _ & _ & A5).
    split; [exact W1|]. split; [exact (proj1 (proj2 B1))|]. split; [exact A1 | exact A5].
  Qed.

  Lemma JB_dflt : forall w, JB w -> JL w.
  Proof.
    intros w (HW & HP & HB). destruct HP as (_ & HL & _ & _ & _ & HC & HWC).
    split; [exact HW|]. split; [exact (proj1 (proj2 HB))|]. split; [exact HL|].
    unfold ubsan_halts.ZlibSpec.zmodel.InflateInv.WCLX. split; [exact HWC|]. unfold
      ubsan_halts.ZlibSpec.zmodel.InflateInv.cinv in HC. cbv zeta in HC. exact (proj1 (proj2 HC)).
  Qed.

  Theorem tr_inf_loop_J : forall w, JB w ->
    trLR (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref flush w) =
      ubsan_halts.ZlibSpec.zmodel.InflateArms.inf_loop ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref flush (trW w).
  Proof using flush NI NO WN TOT0 NOb TOTb NI32 NO32.
    intros w HJ. unfold ubsan_halts.Z.InflateArms.inf_loop, ubsan_halts.ZlibSpec.zmodel.InflateArms.inf_loop. cbv beta.
    assert (EF : ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c (trW
      w)) = ubsan_halts.Z.InflateState.ic_avail_in (ubsan_halts.Z.InflateState.w_c w)
                 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
                   (trW w)) = ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.InflateState.w_c w)) by (split;
                   reflexivity).
    destruct EF as [E1 E2]. rewrite E1, E2.
    apply (tr_iterZ_inv JB trW trLR); [| | | exact HJ].
    - intros a Ha. cbv beta. rewrite <- (tr_dispatch_J a Ha).
      destruct (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush a); reflexivity.
    - intros a a1 Ha E. cbv beta in E.
      destruct (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush a) as [u w1|w1|rc w1]
        eqn:ED; try discriminate E.
      injection E as E. subst a1. exact (JB_step a u w1 Ha ED).
    - intros a _. reflexivity.
  Qed.

  Theorem inf_loop_JL : forall w, JB w ->
    match fst (ubsan_halts.Z.InflateArms.inf_loop ubsan_halts.Z.InflateState.ivar_ref flush w) with
    | ubsan_halts.Z.InflateArms.SLeave => JL (snd (ubsan_halts.Z.InflateArms.inf_loop
      ubsan_halts.Z.InflateState.ivar_ref flush w))
    | ubsan_halts.Z.InflateArms.SRet _ => True
    end.
  Proof using flush NI NO WN TOT0 NOb TOTb NI32 NO32.
    intros w HJ. unfold ubsan_halts.Z.InflateArms.inf_loop.
    apply (iterZ_post JB (fun p => match fst p with ubsan_halts.Z.InflateArms.SLeave => JL (snd p) |
      ubsan_halts.Z.InflateArms.SRet _ => True end)); [| | exact HJ].
    - intros a Ha. cbv beta. destruct (ubsan_halts.Z.InflateArms.dispatch ubsan_halts.Z.InflateState.ivar_ref flush a)
      as [u w1|w1|rc w1] eqn:ED.
      + exact (JB_step a u w1 Ha ED).
      + exact (JB_leave a w1 Ha ED).
      + exact I.
    - intros a Ha. exact (JB_dflt a Ha).
  Qed.
End LoopJ.
