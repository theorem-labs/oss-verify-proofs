(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2SvNext — IH3 context (iii), the starving-anchor S2 chain, step 1 (pc-inflate,           ;       ).
      A hand copy of               (generated from             ) with ONE change: next_twinS takes
      [dispatch ivar_slow NF (partner dI dO W V') <> ALeave yf] (the partner does not leave at once at the twin's
      end) in place of next_twinF's [is_mode (w_s yf) = DONE]. The only use of DONE in next_twinF was to rule out
      that a partner at TYPE leaves at once; the new premise rules it out directly. Every other line is
      Z1fS2dF's. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2d.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFutT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2dH.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section RunF.
  Variables (D fl : Z).
  Notation NF := Z_NO_FLUSH.
  (** the per-trip facts at Z_NO_FLUSH (the big runs) *)
  Hypothesis H_GZ : forall w, FMT w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
  Hypothesis H_PH : forall w, FMT w -> PHz w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHz w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHz w1).
  Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
  Hypothesis H_WIN : forall w,
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> WinEq w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> WinEq w w1).
  (** the leave of the call's last trip, at [fl] *)
  Hypothesis H_GZf : forall w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1.
  Hypothesis H_PHf : forall w, FMT w -> PHz w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHz w1.
  Hypothesis H_PHCf : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHC w1.
  Hypothesis H_QH : forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
    pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> FMT y -> FMT u ->
    MOK D u -> is_mode (w_s y) <> LENGTH -> QHz D a b y u.
  Hypothesis H_partnerf : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
    pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
    dispatch ivar_slow fl Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    pinv NIb NOb WN TOT0 (partner dI dO W V').
  Hypothesis H_exitf : forall NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
    0 <= NOb < 2 ^ 64 -> 0 <= NIb < rt_bud ->
    More dI dO Vm W -> pinv NIs NOs WNs TOTs Vm -> pinv NIb NOb WNb TOTb W ->
    dispatch ivar_slow fl Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    0 <= is_wbits (w_s V') <= 15 ->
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

  Theorem next_twinS : forall NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 m pm yf dI dO Vm W V'
      ans s1 zr asked Lw zc1,
    (forall v, Steps ivar_slow NF y0 v -> RIz NIb NOb WN TOT0 v) ->
    dispatch ivar_slow NF (partner dI dO W V') <> ALeave yf ->
    dispatch ivar_slow fl Vm = ALeave V' -> More dI dO Vm W -> RIz NIs NOs WN TOT0 Vm ->
    pinv NIb NOb WN TOT0 W -> Z0 W -> ir_ret (w_r V') = Z_OK -> 0 <= is_wbits (w_s V') <= 15 ->
    D <= 2 ^ is_wbits (w_s V') ->
    StepsN ivar_slow NF m (partner dI dO W V') pm -> dispatch ivar_slow NF pm = ALeave yf ->
    (forall v, Steps ivar_slow NF (partner dI dO W V') v -> v = partner dI dO W V' \/ Steps ivar_slow NF y0 v) ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    ic_input (w_c W) = arr_of_list Lw ->
    zc_input zc1 = skipn (Z.to_nat (ir_next (w_r V'))) Lw ->
    zc_avail_out zc1 = arr_len (ic_outbuf (w_c W)) - ir_put (w_r V') ->
    zc_strm zc1 = zr_strm zr ->
    RIz NI1 NO1 WN1 TOT1 (call_start s1 zc1) ->
    FutOK D NF (partner dI dO W V') ->
    FutOK D NF (call_start s1 zc1) /\
    exists n1 y1m y1f, StepsN ivar_slow NF n1 (call_start s1 zc1) y1m /\ dispatch ivar_slow NF y1m = ALeave y1f
      /\ ZHistCK.RX (ir_next (w_r V')) (ir_put (w_r V')) y1f yf.
  Proof.
    intros NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 m pm yf dI dO Vm W V' ans s1 zr asked Lw zc1
      Hy0 Hyf Ev M RIm PIW ZW Hret Hwb HDw SNp Ep HPv El Hs1 HLw Hin Hout Hst RI1 HFP.
    set (a := ir_next (w_r V')). set (b := ir_put (w_r V')).
    set (P := partner dI dO W V'). set (y1 := call_start s1 zc1).
    destruct RIm as (PIm & Gm & PHm & PCm).
    pose proof PIW as ((HIb & HOb) & _).
    pose proof PIm as ((HIs & HOs) & _).
    pose proof (H_GZf Vm Gm V' Ev) as GV.
    pose proof (H_PHf Vm Gm PHm V' Ev) as PHV.
    pose proof (H_PHCf NIs NOs WN TOT0 Vm PIm Gm PCm V' Ev) as PCV.
    destruct (H_exitf NIs NOs WN TOT0 NIb NOb WN TOT0 dI dO Vm W V' ans s1 zr asked Lw zc1 HOb HIb M PIm PIW Ev Hret
                Hwb HDw El Hs1 HLw Hin Hout Hst ZW) as (RH & RHC & J0).
    cbv zeta in RH, RHC, J0. fold a b P y1 in RH, RHC, J0.
    set (P1 := if is_mode (w_s P) =? TYPE then wset_s P (iset_mode (w_s P) TYPEDO) else P) in RH, RHC, J0.
    pose proof (H_partnerf NIs NOs WN TOT0 NIb NOb dI dO Vm W V' PIm M PIW Ev Hret) as PIP. fold P in PIP.
    assert (GP : FMT P) by (apply (FMT_state V' P); [reflexivity | exact GV]).
    assert (PHP : PHz P) by exact (PHz_partner dI dO W V' PHV).
    (* the partner P1's run: its states, and its end yf *)
    assert (RunP1 : (exists m1, StepsN ivar_slow NF m1 P1 pm)
                    /\ (forall v, Steps ivar_slow NF P1 v -> (v = P1 /\ is_mode (w_s P1) = TYPEDO) \/ v = P
                                                               \/ Steps ivar_slow NF y0 v)).
    { unfold P1. destruct (Z.eqb_spec (is_mode (w_s P)) TYPE) as [T | T].
      - inversion SNp as [w' H1 H2 | m' w' P2 v Ed1 SN1 H1 H2 H3]; subst.
        + exfalso. exact (Hyf Ep).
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
      - exfalso. exact (Hyf Ep).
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
    assert (RIy : forall v, Steps ivar_slow NF y1 v -> RIz NI1 NO1 WN1 TOT1 v)
      by (intros v Sv; exact (RIz_steps H_GZ H_PH H_PHC NI1 NO1 WN1 TOT1 y1 v Sv (conj PI1 (conj G1 (conj PH1 PC1))))).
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
                   is_mode (w_s ys) <> LENGTH -> QHz D a b ys us).
    { intros ys us Sy Su R L. destruct Hcase as [Pre | (OV & Qy1)].
      2: { apply (QHz_post D). pose proof (QHC_steps NF y1 ys Qy1 Sy) as Qs. unfold QHC in Qs. cbv zeta in Qs. tauto. }
      destruct (RIy ys Sy) as (PIs & Gs & _ & PCs).
      pose proof (FutOK_MOK _ _ _ _ HF1 Su) as Mu.
      assert (Jsu : JR D a b ys us)
        by exact (JR_win D a b y1 P1 ys us (J0 Pre) (Win_steps H_WIN y1 ys Sy) (Win_steps H_WIN P1 us Su)).
      destruct (HP1v us Su) as [(-> & Tm) | [-> | Sy0]].
      - apply QHz_typedo. rewrite (rh_s _ _ _ _ R). exact Tm.
      - exact (H_QH _ _ _ _ _ _ _ _ a b ys P PIs PIP R Jsu PCs Gs GP Mu L).
      - destruct (Hy0 us Sy0) as (PIu & Gu & _ & _).
        exact (H_QH _ _ _ _ _ _ _ _ a b ys us PIs PIu R Jsu PCs Gs Gu Mu L). }
    assert (HCV : forall ys us, Steps ivar_slow NF y1 ys -> Steps ivar_slow NF P1 us -> RelH a b ys us ->
                    is_mode (w_s ys) = LENGTH -> RelHC a b ys us).
    { intros ys us Sy Su R L. destruct (RIy ys Sy) as (_ & _ & PHs & _).
      assert (Lu : is_mode (w_s us) = LENGTH) by (rewrite <- L, (rh_s _ _ _ _ R); reflexivity).
      assert (Oy : ir_out (w_r ys) = ir_left (w_r ys)) by (apply (proj2 PHs); [left; exact L | apply (proj1 PHs); exact L]).
      destruct (HP1v us Su) as [(-> & Tm) | [-> | Sy0]].
      - exfalso. rewrite Lu in Tm. cbv in Tm. discriminate Tm.
      - assert (Ou : ir_out (w_r P) = ir_left (w_r P)) by (apply (proj2 PHP); [left; exact Lu | apply (proj1 PHP); exact Lu]).
        destruct PIP as (_ & LRP & _). destruct P as [sP cP rP]. apply LRNGq_iff in LRP.
        destruct LRP as (SRP & _). unfold SRNGq in SRP. decompose [and] SRP.
        exact (proj2 (relh_hc_acct a b ys _ R Oy Ou ltac:(cbn [w_s]; lia))).
      - destruct (Hy0 us Sy0) as (PIu & _ & PHu & _).
        assert (Ou : ir_out (w_r us) = ir_left (w_r us)) by (apply (proj2 PHu); [left; exact Lu | apply (proj1 PHu); exact Lu]).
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
End RunF.

End RtBudS.
