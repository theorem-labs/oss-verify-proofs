(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2d — the next call's big twin ends where this one's does (pc-inflate,           ; Z1's S2, piece 4)

    After a starved leave of call k at [V'] (from [Vm]), with call k's big twin at [W]:
    - the exit gives the next big twin [y1] RelH / RelHC to the partner [P1] of [V'] (       's [exit_rel]);
    - the partner's run is the big twin's run after one trip, so it ends at the twin's end [yf];
    - layer 2 over the whole run ([track_end3]) carries the relation to the two ends.
    [next_twin]: the next twin's run ends with a leave at [y1f], [RX a b y1f yf].
           's pieces are hypotheses here, in the statements of                         and its amendments. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistComp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2c.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZFutT.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** At TYPEDO no per-mode fact is needed. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma QH_typedo : forall D a b y u, is_mode (w_s y) = TYPEDO -> QH D a b y u.
Proof.
  intros D a b y u Hm. unfold QH. cbv zeta. rewrite Hm.
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ => let Hx := fresh "Hx" in intro Hx; cbv in Hx;
            repeat match goal with Hy : _ \/ _ |- _ => destruct Hy as [Hy | Hy] end; discriminate
  end.
Qed.

Section Run.
  Variable D : Z.
  (**        's per-arm facts (piece 3a and amendments) *)
  Hypothesis H_GZ : forall w, GZ w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
  Hypothesis H_PH : forall w, GZ w -> PH w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
  Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
  Hypothesis H_WIN : forall w,
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> WinEq w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> WinEq w w1).

  Definition RI (NI NO WN TOT0 : Z) (w : iw) : Prop := pinv NI NO WN TOT0 w /\ GZ w /\ PH w /\ PHC w.

  Lemma WinEq_refl : forall w, WinEq w w. Proof. intros w. repeat split. Qed.
  Lemma WinEq_trans : forall w1 w2 w3, WinEq w1 w2 -> WinEq w2 w3 -> WinEq w1 w3.
  Proof. intros w1 w2 w3 (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). repeat split; congruence. Qed.

  Lemma Win_steps : forall w v, Steps ivar_slow NF w v -> WinEq w v.
  Proof.
    intros w v H. induction H as [w | w u v Ed _ IH]; [apply WinEq_refl|].
    exact (WinEq_trans _ _ _ (proj1 (H_WIN w) u Ed) IH).
  Qed.

  Lemma RI_step : forall NI NO WN TOT0 w w1, RI NI NO WN TOT0 w -> dispatch ivar_slow NF w = ARun tt w1 ->
    RI NI NO WN TOT0 w1.
  Proof.
    intros NI NO WN TOT0 w w1 (PI & G & P & C) Ed. pose proof PI as ((HI & HO) & _).
    destruct (dispatch_ok ivar_slow NF NI NO WN TOT0 HI HO w PI) as (_ & A). rewrite Ed in A. destruct A as (PI1 & _).
    split; [exact PI1|]. split; [exact (proj1 (H_GZ w G) w1 Ed)|].
    split; [exact (proj1 (H_PH w G P) w1 Ed) | exact (proj1 (H_PHC NI NO WN TOT0 w PI G C) w1 Ed)].
  Qed.

  Lemma RI_steps : forall NI NO WN TOT0 w v, Steps ivar_slow NF w v -> RI NI NO WN TOT0 w -> RI NI NO WN TOT0 v.
  Proof.
    intros NI NO WN TOT0 w v H. induction H as [w | w u v Ed _ IH]; intros R; [exact R|].
    exact (IH (RI_step NI NO WN TOT0 w u R Ed)).
  Qed.

  (**        's bridge (1), partner transfer (1d) and exit (3b) *)
  Hypothesis H_QH : forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
    pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> GZ y -> GZ u ->
    MOK D u -> is_mode (w_s y) <> LENGTH -> QH D a b y u.
  Hypothesis H_partner : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
    pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
    dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    pinv NIb NOb WN TOT0 (partner dI dO W V').
  Hypothesis H_exit : forall NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
    0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
    More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
    dispatch ivar_slow NF Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    is_mode (w_s V') <> DICTID -> is_mode (w_s V') <> DICT -> 0 <= is_wbits (w_s V') <= 15 ->
    D <= 2 ^ is_wbits (w_s V') ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    ic_input (w_c W) = arr_of_list Lw ->
    zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
    zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
    zc_strm zc1 = zr_strm zr ->
    Z0 W ->
    let a := ir_next (w_r V') in let b := ir_put (w_r V') in
    let y1 := call_start s1 zc1 in
    let P := partner dI dO W V' in
    let P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P in
    (ir_out (w_r V') - ir_left (w_r V') = b -> RelH a b y1 P1)
    /\ (ir_out (w_r V') = ir_left (w_r V') -> RelHC a b y1 P1)
    /\ (ir_out (w_r V') - ir_left (w_r V') = b -> JR D a b y1 P1).

  Lemma GZ_state : forall w w', w_s w' = w_s w -> GZ w -> GZ w'.
  Proof. intros w w' E G. unfold GZ in *. rewrite E. exact G. Qed.

  Lemma GZ_typedo : forall w, GZ w -> is_mode (w_s w) = TYPE -> GZ (wset_s w (iset_mode (w_s w) TYPEDO)).
  Proof.
    intros w (G1 & G2 & G3 & G4 & G5) Hm. unfold GZ. cbn [w_s wset_s is_mode is_wrap is_flags iset_mode].
    split; [exact G1|]. split; [exact G2|]. split; [cbv; discriminate|]. split; [cbv; discriminate|].
    intros _ _ _ _ _. apply G5; rewrite Hm; cbv; discriminate.
  Qed.

  Lemma PH_partner : forall dI dO W V', PH V' -> PH (partner dI dO W V').
  Proof. intros dI dO W V' P. unfold PH in *. cbn [w_s w_r partner ir_out ir_left]. intros M. specialize (P M). lia. Qed.

  Lemma PHC_partner : forall dI dO W V', PHC V' -> PHC (partner dI dO W V').
  Proof. intros dI dO W V' P. unfold PHC in *. cbn [w_s w_r partner ir_out ir_left ir_put]. intros M. specialize (P M). lia. Qed.

  Lemma JR_win : forall a b y u y' u', JR D a b y u -> WinEq y y' -> WinEq u u' -> JR D a b y' u'.
  Proof.
    intros a b y u y' u' J (_ & _ & Ey & _) (_ & _ & _ & Eu & _). unfold JR in *. rewrite Ey, Eu. exact J.
  Qed.

  (** After CHECK the run stays in a post-CHECK mode (each trip there runs only into BAD). *)
  Lemma QHC_steps : forall fl y ys, QHC y -> Steps ivar_slow fl y ys -> QHC ys.
  Proof.
    intros fl y ys Q H. revert Q. induction H as [w | w u v Ed _ IH]; intros Q; [exact Q|]. apply IH.
    assert (Mu : is_mode (w_s u) = BAD).
    { apply (run_post_bad fl w u); [| exact Ed]. unfold QHC in Q. cbv zeta in Q. tauto. }
    unfold QHC. rewrite Mu. right; right; left. reflexivity.
  Qed.

  (** QH asks nothing of a pair in DONE, BAD, MEM or SYNC. *)
  Lemma QH_post : forall a b y u, is_mode (w_s y) = DONE \/ is_mode (w_s y) = BAD \/ is_mode (w_s y) = MEM
    \/ is_mode (w_s y) = SYNC -> QH D a b y u.
  Proof.
    intros a b y u HM. unfold QH. cbv zeta.
    destruct HM as [M|[M|[M|M]]]; rewrite M;
      unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
        COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM,
        SYNC;
      repeat split; try (intros HX; exfalso; lia); lia.
  Qed.

  Theorem next_twin : forall NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 m pm yf dI dO Vm W V'
      ans s1 zr asked Lw zc1,
    (forall v, Steps ivar_slow NF y0 v -> RI NIb NOb WN TOT0 v) ->
    is_mode (w_s yf) = DONE ->
    dispatch ivar_slow NF Vm = ALeave V' -> More dI dO Vm W -> RI NIs NOs WN TOT0 Vm ->
    pinv NIb NOb WN TOT0 W -> Z0 W -> ir_ret (w_r V') = Z_OK -> 0 <= is_wbits (w_s V') <= 15 ->
    D <= 2 ^ is_wbits (w_s V') ->
    StepsN ivar_slow NF m (partner dI dO W V') pm -> dispatch ivar_slow NF pm = ALeave yf ->
    (forall v, Steps ivar_slow NF (partner dI dO W V') v -> v = partner dI dO W V' \/ Steps ivar_slow NF y0 v) ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    ic_input (w_c W) = arr_of_list Lw ->
    zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
    zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
    zc_strm zc1 = zr_strm zr ->
    RI NI1 NO1 WN1 TOT1 (call_start s1 zc1) ->
    FutOK D NF (partner dI dO W V') ->
    FutOK D NF (call_start s1 zc1) /\
    exists n1 y1m y1f, StepsN ivar_slow NF n1 (call_start s1 zc1) y1m /\ dispatch ivar_slow NF y1m = ALeave y1f
      /\ UB.R2.ZHistCK.RX (ir_next (w_r V')) (ir_put (w_r V')) y1f yf.
  Proof.
    intros NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 m pm yf dI dO Vm W V' ans s1 zr asked Lw zc1
      Hy0 Hyf Ev M RIm PIW ZW Hret Hwb HDw SNp Ep HPv El Hs1 HLw Hin Hout Hst RI1 HFP.
    set (a := ir_next (w_r V')). set (b := ir_put (w_r V')).
    set (P := partner dI dO W V'). set (y1 := call_start s1 zc1).
    destruct RIm as (PIm & Gm & PHm & PCm).
    pose proof PIW as ((HIb & HOb) & _).
    pose proof PIm as ((HIs & HOs) & _).
    pose proof (proj2 (H_GZ Vm Gm) V' Ev) as GV.
    pose proof (proj2 (H_PH Vm Gm PHm) V' Ev) as PHV.
    pose proof (proj2 (H_PHC NIs NOs WN TOT0 Vm PIm Gm PCm) V' Ev) as PCV.
    destruct GV as (GV1 & GV2 & GV3 & GV4 & GV5).
    destruct (H_exit NIs NOs WN TOT0 NIb NOb WN TOT0 dI dO Vm W V' ans s1 zr asked Lw zc1 HOb HIb M PIm PIW Ev Hret
                GV3 GV4 Hwb HDw El Hs1 HLw Hin Hout Hst ZW) as (RH & RHC & J0).
    cbv zeta in RH, RHC, J0. fold a b P y1 in RH, RHC, J0.
    set (P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P) in RH, RHC, J0.
    pose proof (H_partner NIs NOs WN TOT0 NIb NOb dI dO Vm W V' PIm M PIW Ev Hret) as PIP. fold P in PIP.
    assert (GP : GZ P) by (apply (GZ_state V' P); [reflexivity | repeat split; assumption]).
    assert (PHP : PH P) by exact (PH_partner dI dO W V' PHV).
    (* the partner P1's run: its states, and its end yf *)
    assert (RunP1 : (exists m1, StepsN ivar_slow NF m1 P1 pm)
                    /\ (forall v, Steps ivar_slow NF P1 v -> (v = P1 /\ is_mode (w_s P1) = TYPEDO) \/ v = P
                                                               \/ Steps ivar_slow NF y0 v)).
    { unfold P1. destruct (Z.eqb_spec (is_mode (w_s P)) TYPE) as [T | T].
      - inversion SNp as [w' H1 H2 | m' w' P2 v Ed1 SN1 H1 H2 H3]; subst.
        + exfalso. pose proof (typedo_leave_mode P yf T Ep) as TT. rewrite Hyf in TT. cbv in TT. discriminate TT.
        + pose proof (typedo_dispatch P P2 T Ed1) as Ed1'.
          split; [exists (S m'); exact (SNS _ _ m' _ P2 pm Ed1' SN1)|].
          intros v Sv. inversion Sv as [w' H1 H2 | w' u v' Ed2 Sv' H1 H2]; subst.
          * left. split; [reflexivity|]. reflexivity.
          * rewrite Ed1' in Ed2. injection Ed2 as <-. right.
            exact (HPv v (St_step _ _ _ _ _ Ed1 Sv')).
      - split; [exists m; exact SNp|]. intros v Sv. destruct (HPv v Sv) as [-> | Sy]; [right; left; reflexivity|].
        right; right; exact Sy. }
    destruct RunP1 as ((m1 & SNP1) & HP1v).
    (* the partner's distance bound, at P1 *)
    assert (HF1 : FutOK D NF P1).
    { unfold P1. destruct (Z.eqb_spec (is_mode (w_s P)) TYPE) as [T | T]; [| exact HFP].
      inversion SNp as [w' H1 H2 | m' w' P2 v Ed1 SN1 H1 H2 H3]; subst.
      - exfalso. pose proof (typedo_leave_mode P yf T Ep) as TT. rewrite Hyf in TT. cbv in TT. discriminate TT.
      - pose proof (typedo_dispatch P P2 T Ed1) as Ed1'.
        intros v Sv. inversion Sv as [w2 H4 H5 | w2 u2 v2 Ed2 Sv2 H4 H5]; subst.
        + split.
          * intros Hm. exfalso. change (is_mode (iset_mode (w_s P) TYPEDO)) with TYPEDO in Hm. cbv in Hm.
            discriminate Hm.
          * intros _ u' Hu'. rewrite Ed1' in Hu'. destruct Hu' as [Hu' | Hu']; [injection Hu' as <- | discriminate Hu'].
            apply (proj2 (HFP P (St_refl _ _ _))); [rewrite T; cbv; discriminate | left; exact Ed1].
        + rewrite Ed1' in Ed2. injection Ed2 as <-. exact (HFP v (St_step _ _ _ _ _ Ed1 Sv2)). }
    assert (EP1 : Ends ivar_slow NF pm) by (intros x; rewrite Ep; discriminate).
    (* the next twin's run ends *)
    destruct RI1 as (PI1 & G1 & PH1 & PC1).
    pose proof PI1 as ((HI1 & HO1) & _).
    destruct (run_ends ivar_slow NF NI1 NO1 WN1 TOT1 HI1 HO1 y1 PI1) as (n1 & y1m & SN1 & En1 & _ & _).
    assert (RIy : forall v, Steps ivar_slow NF y1 v -> RI NI1 NO1 WN1 TOT1 v)
      by (intros v Sv; exact (RI_steps NI1 NO1 WN1 TOT1 y1 v Sv (conj PI1 (conj G1 (conj PH1 PC1))))).
    (* the phase the next call starts in: before CHECK's accounting (RelH), or after it (RelHC, a post-CHECK mode) *)
    assert (Hcase : ir_out (w_r V') - ir_left (w_r V') = b \/ (ir_out (w_r V') = ir_left (w_r V') /\ QHC y1)).
    { pose proof PIP as (_ & _ & _ & XP & _). destruct XP as (_ & _ & [Pre | (Post & Cm)]).
      - left. unfold P in Pre. cbn [w_r partner ir_out ir_left ir_put] in Pre. fold b. lia.
      - destruct (Z.eq_dec (ir_out (w_r V') - ir_left (w_r V')) b) as [Pre | NPre]; [left; exact Pre | right].
        assert (OV : ir_out (w_r V') = ir_left (w_r V'))
          by (unfold P in Post; cbn [w_r partner ir_out ir_left] in Post; lia).
        split; [exact OV|].
        pose proof (RHC OV) as Rc.
        assert (Mne : is_mode (w_s V') <> CHECK) by (intros MC; apply NPre; exact (PCV MC)).
        assert (MP : is_mode (w_s P) = is_mode (w_s V')) by reflexivity.
        assert (My1 : is_mode (w_s y1) = is_mode (w_s V')).
        { rewrite (rc_s _ _ _ _ Rc). unfold P1. destruct (Z.eqb_spec (is_mode (w_s P)) TYPE) as [T | T].
          - exfalso. rewrite MP in T, Cm. rewrite T in Cm. cbv in Cm. apply Cm. reflexivity.
          - reflexivity. }
        unfold QHC. rewrite My1. rewrite MP in Cm.
        pose proof PIP as (_ & LRP & _). unfold P, partner in LRP. apply LRNGq_S in LRP.
        destruct LRP as ((_ & HM) & _).
        unfold CHECK, LENGTH, DONE, BAD, MEM, SYNC in *. lia. }
    (* layer 2 over the run, from (y1, P1) *)
    assert (HQ : forall ys us, Steps ivar_slow NF y1 ys -> Steps ivar_slow NF P1 us -> RelH a b ys us ->
                   is_mode (w_s ys) <> LENGTH -> QH D a b ys us).
    { intros ys us Sy Su R L. destruct Hcase as [Pre | (OV & Qy1)].
      2: { apply QH_post. pose proof (QHC_steps NF y1 ys Qy1 Sy) as Qs. unfold QHC in Qs. cbv zeta in Qs. tauto. }
      destruct (RIy ys Sy) as (PIs & Gs & _ & PCs).
      pose proof (FutOK_MOK _ _ _ _ HF1 Su) as Mu.
      assert (Jsu : JR D a b ys us)
        by exact (JR_win a b y1 P1 ys us (J0 Pre) (Win_steps y1 ys Sy) (Win_steps P1 us Su)).
      destruct (HP1v us Su) as [(-> & Tm) | [-> | Sy0]].
      - apply QH_typedo. rewrite (rh_s _ _ _ _ R). exact Tm.
      - exact (H_QH _ _ _ _ _ _ _ _ a b ys P PIs PIP R Jsu PCs Gs GP Mu L).
      - destruct (Hy0 us Sy0) as (PIu & Gu & _ & _).
        exact (H_QH _ _ _ _ _ _ _ _ a b ys us PIs PIu R Jsu PCs Gs Gu Mu L). }
    assert (HCV : forall ys us, Steps ivar_slow NF y1 ys -> Steps ivar_slow NF P1 us -> RelH a b ys us ->
                    is_mode (w_s ys) = LENGTH -> RelHC a b ys us).
    { intros ys us Sy Su R L. destruct (RIy ys Sy) as (_ & _ & PHs & _).
      assert (Lu : is_mode (w_s us) = LENGTH) by (rewrite <- L, (rh_s _ _ _ _ R); reflexivity).
      assert (Oy : ir_out (w_r ys) = ir_left (w_r ys)) by (apply PHs; left; exact L).
      destruct (HP1v us Su) as [(-> & Tm) | [-> | Sy0]].
      - exfalso. rewrite Lu in Tm. cbv in Tm. discriminate Tm.
      - assert (Ou : ir_out (w_r P) = ir_left (w_r P)) by (apply PHP; left; exact Lu).
        destruct PIP as (_ & LRP & _). destruct P as [sP cP rP]. apply LRNGq_iff in LRP.
        destruct LRP as (SRP & _). unfold SRNGq in SRP. decompose [and] SRP.
        exact (proj2 (relh_hc_acct a b ys _ R Oy Ou ltac:(cbn [w_s]; lia))).
      - destruct (Hy0 us Sy0) as (PIu & _ & PHu & _).
        assert (Ou : ir_out (w_r us) = ir_left (w_r us)) by (apply PHu; left; exact Lu).
        destruct PIu as (_ & LRu & _). destruct us as [su cu ru]. apply LRNGq_iff in LRu.
        destruct LRu as (SRu & _). unfold SRNGq in SRu. decompose [and] SRu.
        exact (proj2 (relh_hc_acct a b ys _ R Oy Ou ltac:(cbn [w_s]; lia))). }
    (* the start pair *)
    assert (R0 : RXQ a b y1 P1).
    { destruct Hcase as [Pre | (OV & Qy1)]; [left; apply RH; exact Pre | right; split; [exact (RHC OV) | exact Qy1]]. }
    (* I4a: the next call's twin carries the distance bound too *)
    split; [exact (fut_transfer D NF a b y1 P1 HQ HCV HF1 R0)|].
    destruct (track_end3 D NF a b y1 P1 HQ HCV HF1 n1 y1 P1 y1m (St_refl _ _ _) (St_refl _ _ _) R0 SN1) as (TL & TR).
    destruct (dispatch ivar_slow NF y1m) as [[] y1x | y1f | rc y1f] eqn:Ey1.
    - exfalso. exact (En1 y1x Ey1).
    - destruct (TL y1f eq_refl) as (um & uf & Sum & Eum & Rf).
      assert (Eu : Ends ivar_slow NF um) by (intros x; rewrite Eum; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SNP1 EP1 Sum Eu) as <-. rewrite Ep in Eum. injection Eum as <-.
      exists n1, y1m, y1f. split; [exact SN1|]. split; [exact Ey1 | exact Rf].
    - exfalso. destruct (TR rc y1f eq_refl) as (um & uf & Sum & Eum & _).
      assert (Eu : Ends ivar_slow NF um) by (intros x; rewrite Eum; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SNP1 EP1 Sum Eu) as <-. rewrite Ep in Eum. discriminate Eum.
  Qed.
End Run.

(** The two ends compose: the next twin's end against the one call's end. *)
Theorem twin_compose : forall a b A B y1f yf zf, UB.R2.ZHistCK.RX a b y1f yf -> RelHC A B yf zf ->
  is_mode (w_s yf) = DONE -> PH y1f -> PH yf -> 0 <= is_total (w_s yf) < 2 ^ 64 ->
  (is_whave (w_s zf) + B <= is_wsize (w_s yf) \/ is_wsize (w_s y1f) <= is_wsize (w_s yf)) ->
  RelHC (a + A) (b + B) y1f zf.
Proof.
  intros a b A B y1f yf zf [R | R] Rz Hd P1 P0 Ht W.
  - assert (Hd1 : is_mode (w_s y1f) = DONE) by (rewrite (rh_s _ _ _ _ R); exact Hd).
    destruct (relh_hc_acct a b y1f yf R (P1 (or_intror Hd1)) (P0 (or_intror Hd)) Ht) as (_ & Rc).
    exact (relhc_trans a b A B y1f yf zf Rc Rz W).
  - exact (relhc_trans a b A B y1f yf zf R Rz W).
Qed.

End RtBudS.
