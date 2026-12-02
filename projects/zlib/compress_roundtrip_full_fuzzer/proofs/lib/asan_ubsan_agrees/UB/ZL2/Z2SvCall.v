(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2SvCall — IH3 context (iii), the starving-anchor S2 chain, step 2 (pc-inflate,           ;       ).
      A hand copy of               (generated from             ) for an anchor [zf] that is NOT the end of the
      stream: the leave of the one call on a flush-point prefix F of the frame, which writes x and returns Z_OK.
      The changes:
      - the anchor facts: ZS1 (zf not at BAD / MEM / SYNC) and ZF5 (ret Z_OK) for ZF1 (DONE) / ZF5 (END); no ZF6;
      - the end relation is [RMin] (ZL2/Z1fEnd, the fields RelH and RelHC share), which composes by arithmetic
        (rmin_trans): no DONE and no window condition are needed to compose;
      - call_end: a call that reaches its twin's end has written all of x (B + |out| = |x|);
      - call_mid: either the call has written all of x, or the next twin runs to an RMin end (next_twinS of
        ZL2/Z2SvNext, whose premise holds unless the partner leaves at once, i.e. unless all of x is written);
      - call_rel: a leave at DONE contradicts the anchor (its twin would end at Z_STREAM_END, the anchor at Z_OK);
        the conclusion is "all of x written" or the middle outcome with an RMin end. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2g.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistComp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2c.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2h.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bExit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bLeave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2i.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFutT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2dH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2dF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fEnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fLoopW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fMatch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2SvNext.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Call.
  Variables (F x : list Z) (zf : iw) (Rz : Z).
  (** I4a: the distance bound D and the session's window WB (wbits, 1..15). *)
  Variables (D WB : Z).
  (** I4b: the call's flush, and the leave facts of its last trip at that flush (ZL2/I4bTrav at fl) *)
  Variable fl : Z.
  Hypothesis Hfl : fl <> Z_FINISH.
  Hypothesis H_GZf : forall w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1.
  Hypothesis H_PHf : forall w, FMT w -> PHz w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHz w1.
  Hypothesis H_PHCf : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHC w1.
  Hypothesis H_WINf : forall w w1, dispatch ivar_slow fl w = ALeave w1 -> WinEq w w1.
  Hypothesis H_OFf : forall w, 0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 ->
      ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w).
  Hypothesis HWB : 0 < WB <= 15.
  Hypothesis HDW : D <= 2 ^ WB.
  Hypothesis ZS1 : is_mode (w_s zf) <> BAD /\ is_mode (w_s zf) <> MEM /\ is_mode (w_s zf) <> SYNC.
  Hypothesis ZF2 : ir_next (w_r zf) = zlength F.
  Hypothesis ZF3 : ir_put (w_r zf) = zlength x.
  Hypothesis ZF4 : forall j, 0 <= j < zlength x -> arr_get (ic_outbuf (w_c zf)) j = nth (Z.to_nat j) x 0.
  Hypothesis ZF5 : ir_ret (w_r zf) = Z_OK.
  Hypothesis HRz : zlength x <= Rz < 2 ^ 64.

  (** R2/ZS2iH.ends_bad for an end with ret Z_OK: a run through BAD / MEM / SYNC never leaves with Z_OK. *)
  Lemma ends_bad_ok : forall fl0 w m pm yf,
    is_mode (w_s w) = BAD \/ is_mode (w_s w) = MEM \/ is_mode (w_s w) = SYNC ->
    StepsN ivar_slow fl0 m w pm -> dispatch ivar_slow fl0 pm = ALeave yf -> ir_ret (w_r yf) = Z_OK -> False.
  Proof.
    intros fl0 w m pm yf HM SN Ep Hd.
    assert (Dw : dispatch ivar_slow fl0 w = ALeave (wset_r w (irset_ret (w_r w) Z_DATA_ERROR))
                 \/ (exists rc, dispatch ivar_slow fl0 w = ARet rc w)).
    { destruct HM as [M | [M | M]].
      - left. exact (disp_bad fl0 w M).
      - right. exists Z_MEM_ERROR. exact (disp_mem fl0 w M).
      - right. exists Z_STREAM_ERROR. exact (disp_sync fl0 w M). }
    inversion SN as [w' H1 H2 | m' w' u v Ed _ H1 H2 H3]; subst.
    - destruct Dw as [Dw | (rc & Dw)]; rewrite Dw in Ep; [| discriminate Ep].
      injection Ep as <-. cbn [w_r wset_r irset_ret ir_ret] in Hd. clear - rtbud_ge__ Hd. cbv in Hd. discriminate Hd.
    - destruct Dw as [Dw | (rc & Dw)]; rewrite Dw in Ed; discriminate Ed.
  Qed.

  Definition zcb (A B : Z) (zs : zstrm) : ZCall :=
    mkZCall (map (fun v => v mod 256) (skipn (Z.to_nat A) F)) (Rz - B) zs.

  (** The end of a big twin, read through the one call's end: its output below put is x from B on. *)
  Lemma end_out : forall A B yf, RMin A B yf zf -> 0 <= B <= zlength x ->
    arr_slice (ic_outbuf (w_c yf)) 0 (ir_put (w_r yf)) = skipn (Z.to_nat B) x
    /\ ir_put (w_r yf) = zlength x - B /\ ir_next (w_r yf) = zlength F - A /\ ir_ret (w_r yf) = Z_OK
    /\ is_mode (w_s yf) = is_mode (w_s zf).
  Proof.
    intros A B yf R HB.
    destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rrt Rip Rob Rol Rms Ra Rb Rnh].
    assert (Pf : ir_put (w_r yf) = zlength x - B) by lia.
    split.
    - rewrite Pf. rewrite (slice_agree (ic_outbuf (w_c yf)) (ic_outbuf (w_c zf)) (zlength x - B) 0 B) by
        (try lia; intros k Hk; rewrite Z.add_0_l, Rob by lia; f_equal; lia).
      rewrite (slice_list (ic_outbuf (w_c zf)) x (zlength x - B) B) by (try lia; intros j Hj; apply ZF4; lia).
      apply firstn_all2. rewrite length_skipn. unfold zlength in *. lia.
    - split; [exact Pf|]. split; [lia|]. split; [congruence|]. rewrite Rs. reflexivity.
  Qed.

  (**        's pieces *)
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
  Hypothesis H_OF : forall w, 0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> OFr w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 ->
          ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w)).
  Hypothesis H_PRE : forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w -> FMT w ->
    PRE' w.

  (** A call that reached its twin's end has written all of x, and answers Z_OK or Z_BUF_ERROR. *)
  Theorem call_end : forall A B ans s1 zr asked V' yf dI dO,
    0 <= B <= zlength x -> RMin A B yf zf -> More dI dO V' yf ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ zr_output zr = skipn (Z.to_nat B) x
    /\ B + zlength (zr_output zr) = zlength x.
  Proof.
    intros A B ans s1 zr asked V' yf dI dO HB R M El Hm1.
    destruct (end_out A B yf R HB) as (O1 & O2 & O3 & O4 & O5).
    pose proof (mo_s _ _ _ _ M) as Ms.
    assert (MV : is_mode (w_s V') <> MEM) by (rewrite <- Ms, O5; exact (proj1 (proj2 ZS1))).
    destruct (inf_leave_fields ans NF V' s1 zr asked El Hm1 MV) as (L1 & L2 & L3 & L4).
    assert (Eo : arr_slice (ic_outbuf (w_c V')) 0 (ir_put (w_r V')) = skipn (Z.to_nat B) x).
    { rewrite <- O1, <- (mo_put _ _ _ _ M). apply slice_agree; [pose proof (mo_putV _ _ _ _ M); lia|].
      intros k Hk. rewrite (mo_outbuf _ _ _ _ M). reflexivity. }
    rewrite Eo in L2.
    assert (Rt : ir_ret (w_r V') = Z_OK) by (rewrite <- (mo_ret _ _ _ _ M); exact O4).
    split; [destruct L3 as [L3 | (L3 & _)]; [left; rewrite L3; exact Rt | right; exact L3]|].
    split; [exact L2|]. rewrite L2, zlen_skipn by lia. lia.
  Qed.

  Hypothesis H_QH : forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
    pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> FMT y -> FMT u ->
    MOK D u -> is_mode (w_s y) <> LENGTH -> QHz D a b y u.
  Hypothesis H_partner : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
    pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
    dispatch ivar_slow fl Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    pinv NIb NOb WN TOT0 (partner dI dO W V').
  Hypothesis H_exit : forall NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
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

  (** The call's middle outcome: a starved leave whose exit keeps the session going, unless it wrote all of x. *)
  Theorem call_mid : forall NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 n ym yf A B dI dO Vm W V' m pm
      ans s1 zr asked,
    0 <= A -> 0 <= B <= zlength x -> (0 < B -> is_wsize s1 <= is_wsize (w_s y0)) ->
    (forall v, Steps ivar_slow NF y0 v -> RIz NIb NOb WN TOT0 v) ->
    StepsN ivar_slow NF n y0 ym -> dispatch ivar_slow NF ym = ALeave yf -> RMin A B yf zf ->
    dispatch ivar_slow fl Vm = ALeave V' -> More dI dO Vm W -> RIz NIs NOs WN TOT0 Vm ->
    pinv NIb NOb WN TOT0 W -> Z0 W -> ir_ret (w_r V') = Z_OK -> is_wbits (w_s V') = WB ->
    (Steps ivar_slow NF y0 W
     \/ exists um w0, Steps ivar_slow NF y0 um /\ dispatch ivar_slow NF W = ARun tt um
          /\ Steps ivar_slow NF y0 w0 /\ is_mode (w_s w0) <> LIT /\ dispatch ivar_slow NF w0 = ARun tt um) ->
    StepsN ivar_slow NF m (partner dI dO W V') pm -> dispatch ivar_slow NF pm = ALeave yf ->
    (forall v, Steps ivar_slow NF (partner dI dO W V') v -> v = partner dI dO W V' \/ Steps ivar_slow NF y0 v) ->
    inf_leave_p ans NF V' = ((s1, zr), asked) -> is_mode s1 <> MEM ->
    ic_input (w_c W) = arr_of_list (map (fun v => v mod 256) (skipn (Z.to_nat A) F)) ->
    arr_len (ic_outbuf (w_c W)) = Rz - B ->
    RIz NI1 NO1 WN1 TOT1 (call_start s1 (zcb (A + ir_next (w_r V')) (B + ir_put (w_r V')) (zr_strm zr))) ->
    FutOK D NF (partner dI dO W V') ->
    zr_consumed zr = ir_next (w_r V') /\ zlength (zr_output zr) = ir_put (w_r V')
    /\ zr_output zr = firstn (length (zr_output zr)) (skipn (Z.to_nat B) x) /\ B + ir_put (w_r V') <= zlength x
    /\ (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR)
    /\ (B + ir_put (w_r V') = zlength x
        \/ FutOK D NF (call_start s1 (zcb (A + ir_next (w_r V')) (B + ir_put (w_r V')) (zr_strm zr)))
           /\ exists n1 y1m y1f,
                StepsN ivar_slow NF n1 (call_start s1 (zcb (A + ir_next (w_r V')) (B + ir_put (w_r V')) (zr_strm zr))) y1m
                /\ dispatch ivar_slow NF y1m = ALeave y1f
                /\ RMin (ir_next (w_r V') + A) (ir_put (w_r V') + B) y1f zf).
  Proof.
    intros NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 n ym yf A B dI dO Vm W V' m pm ans s1 zr asked
      HA HB HwB Hy0 SN Ed R Ev M RIm PIW ZW Hret Hwb HW SNp Ep HPv El Hs1 HLw HLo RI1 HFP.
    destruct (end_out A B yf R HB) as (O1 & O2 & O3 & O4 & O5).
    pose proof RIm as (PIm & Gm & PHm & PCm).
    set (P := partner dI dO W V') in *.
    assert (MV : is_mode (w_s V') <> MEM).
    { intros MM. assert (MP : is_mode (w_s P) = MEM) by exact MM.
      assert (DP : dispatch ivar_slow NF P = ARet Z_MEM_ERROR P).
      { rewrite (ZDisp.dispatch_sel NF P), MP. reflexivity. }
      inversion SNp as [w' H1 H2 | m' w' P2 v Ed1 _ H1 H2 H3]; subst.
      - rewrite DP in Ep. discriminate Ep.
      - rewrite DP in Ed1. discriminate Ed1. }
    destruct (inf_leave_fields ans NF V' s1 zr asked El Hs1 MV) as (L1 & L2 & L3 & L4).
    destruct (pinv_rng3 _ _ _ _ _ PIm) as (Rm1 & Rm2 & Rm3).
    destruct (H_OFf Vm Rm1 Rm2 Rm3 V' Ev) as (Pv & Bv).
    assert (Eym : Ends ivar_slow NF ym) by (intros x0; rewrite Ed; discriminate).
    (* the twin's buffer at W agrees with its end below put_W *)
    assert (WY : ir_put (w_r W) <= ir_put (w_r yf)
                 /\ forall i, i < ir_put (w_r W) -> arr_get (ic_outbuf (w_c yf)) i = arr_get (ic_outbuf (w_c W)) i).
    { destruct (pinv_rng3 _ _ _ _ _ (proj1 (Hy0 ym (StepsN_Steps _ _ _ _ _ SN)))) as (Ry1 & Ry2 & Ry3).
      destruct (proj2 (H_OF ym Ry1 Ry2 Ry3) yf Ed) as (Py & By).
      assert (Gen : forall u, Steps ivar_slow NF y0 u ->
                ir_put (w_r u) <= ir_put (w_r yf)
                /\ forall i, i < ir_put (w_r u) -> arr_get (ic_outbuf (w_c yf)) i = arr_get (ic_outbuf (w_c u)) i).
      { intros u Su. destruct (before_end _ _ _ _ Su n ym SN Eym) as (j & _ & SNj).
        destruct (OF_steps H_OF _ _ _ _ u ym (proj1 (Hy0 u Su)) (StepsN_Steps _ _ _ _ _ SNj)) as (Q1 & Q2 & _).
        rewrite Py, By. split; [exact Q1 | exact Q2]. }
      destruct HW as [SW | (um & w0 & Su & Du & _ & _ & _)].
      - exact (Gen W SW).
      - destruct (Gen um Su) as (G1 & G2).
        destruct (pinv_rng3 _ _ _ _ _ PIW) as (Rw1 & Rw2 & Rw3).
        destruct (proj1 (H_OF W Rw1 Rw2 Rw3) um Du) as (F1 & F2 & _).
        split; [lia|]. intros i Hi. rewrite (G2 i ltac:(lia)). exact (F2 i Hi). }
    destruct WY as (WY1 & WY2).
    assert (PW : ir_put (w_r W) = ir_put (w_r V')) by (rewrite Pv; exact (mo_put _ _ _ _ M)).
    assert (Hp0 : 0 <= ir_put (w_r V')) by (rewrite <- PW, (mo_put _ _ _ _ M); exact (mo_putV _ _ _ _ M)).
    assert (Hpx : B + ir_put (w_r V') <= zlength x) by lia.
    assert (Eout : zr_output zr = firstn (Z.to_nat (ir_put (w_r V'))) (skipn (Z.to_nat B) x)).
    { rewrite L2. pose proof (rm_outbuf _ _ _ _ R) as Rob.
      rewrite (slice_agree (ic_outbuf (w_c V')) (ic_outbuf (w_c zf)) (ir_put (w_r V')) 0 B Hp0).
      - apply slice_list; try lia. intros j Hj. apply ZF4. lia.
      - intros k Hk. rewrite Z.add_0_l, Bv, <- (mo_outbuf _ _ _ _ M), <- WY2 by lia. rewrite Rob by lia. f_equal. lia. }
    assert (Hlen : zlength (zr_output zr) = ir_put (w_r V')).
    { rewrite Eout. unfold zlength. rewrite length_firstn, length_skipn. unfold zlength in Hpx. lia. }
    split; [exact L1|]. split; [exact Hlen|].
    split; [rewrite Eout at 1; f_equal; unfold zlength in Hlen; lia|].
    split; [exact Hpx|].
    split; [destruct L3 as [L3 | (L3 & _)]; [left; rewrite L3; exact Hret | right; exact L3]|].
    (* all of x written: done; otherwise the partner does not leave at once at the twin's end *)
    destruct (Z.eq_dec (B + ir_put (w_r V')) (zlength x)) as [Hend | Hne]; [left; exact Hend | right].
    assert (Hnl : dispatch ivar_slow NF P <> ALeave yf).
    { intros EL.
      pose proof (H_partner NIs NOs WN TOT0 NIb NOb dI dO Vm W V' PIm M PIW Ev Hret) as PIP. fold P in PIP.
      destruct (pinv_rng3 _ _ _ _ _ PIP) as (Q1 & Q2 & Q3).
      destruct (proj2 (H_OF P Q1 Q2 Q3) yf EL) as (Py & _).
      assert (PP : ir_put (w_r P) = ir_put (w_r V')) by reflexivity.
      apply Hne. lia. }
    (* the next twin *)
    set (a := ir_next (w_r V')) in *. set (b := ir_put (w_r V')) in *.
    assert (Ha0 : 0 <= a).
    { pose proof (H_partner NIs NOs WN TOT0 NIb NOb dI dO Vm W V' PIm M PIW Ev Hret) as (_ & LRP & _).
      unfold partner in LRP. apply LRNGq_R in LRP. unfold RINV in LRP. cbn [ir_next] in LRP. unfold a. lia. }
    destruct (next_twinS D fl H_GZ H_PH H_PHC H_WIN H_GZf H_PHf H_PHCf H_QH H_partner H_exit NIs NOs NIb NOb NI1 NO1 WN TOT0 WN1 TOT1 y0 m pm
                yf dI dO Vm W V' ans s1 zr asked (map (fun v => v mod 256) (skipn (Z.to_nat A) F))
                (zcb (A + a) (B + b) (zr_strm zr)) Hy0 Hnl Ev M RIm PIW ZW Hret ltac:(rewrite Hwb; lia)
                ltac:(rewrite Hwb; exact HDW) SNp Ep HPv El Hs1 HLw)
      as (HFn & n1 & y1m & y1f & SN1 & E1 & RX1).
    - cbn [zcb zc_input]. rewrite skipn_map, skipn_skipn. f_equal. f_equal. lia.
    - cbn [zcb zc_avail_out]. rewrite HLo. lia.
    - reflexivity.
    - exact RI1.
    - exact HFP.
    - split; [exact HFn|]. exists n1, y1m, y1f. split; [exact SN1|]. split; [exact E1|].
      (* compose with the one call's end: RMin composes by arithmetic *)
      exact (rmin_trans a b A B y1f yf zf (RMin_of_RX _ _ _ _ RX1) R).
  Qed.

  (** ** The one-call relation *)

  (** [SI]: the state invariant at a call boundary (instantiated in the session layer:        's UI, FMT, wbits 15). *)
  Variable SI : inflate_state -> Prop.
  Hypothesis H_entry : forall s zc, SI s -> zcall_ok zc ->
    RIz (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc)) (call_start s zc).
  Hypothesis H_leave : forall NI NO WN TOT Vm V' ans s1 zr asked, RIz NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow fl Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SI s1 /\ zret_ok zr.
  (**        's traversal: KEEP (       /       ), RET_dispatch (       /       ); ZBridge's pinv_more. *)
  Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
  Hypothesis H_KEEPf : forall w, FMT w -> is_wbits (w_s w) = WB -> forall w1, dispatch ivar_slow fl w = ALeave w1 ->
    KEEP w w1.
  Hypothesis H_RET : forall w w1, dispatch ivar_slow fl w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
    (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
    \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
    \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).
  (** For (d), asks of         with no input a trip never reaches DONE; a leave at LENGTH holds < 32 bits. *)
  Hypothesis H_NOIN : forall w, FMT w -> ir_have (w_r w) = 0 ->
    0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->   (*                 COPY / EXTRA ranges *)
    is_mode (w_s w) <> DONE -> (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32) ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 ->
       ir_have (w_r w1) = 0 /\ is_mode (w_s w1) <> DONE /\ (is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32))
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> is_mode (w_s w1) <> DONE).
  Hypothesis H_LEAVELEN : forall w w1, dispatch ivar_slow NF w = ALeave w1 ->
    is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32.

  (** A run with no input never leaves at DONE. *)
  Lemma noin_run : forall m w pm yf, FMT w -> ir_have (w_r w) = 0 -> is_mode (w_s w) <> DONE ->
    (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32) ->
    (forall v, Steps ivar_slow NF w v -> 0 <= ir_left (w_r v) /\ 0 <= is_length (w_s v)) ->
    StepsN ivar_slow NF m w pm -> dispatch ivar_slow NF pm = ALeave yf -> is_mode (w_s yf) <> DONE.
  Proof.
    intros m w pm yf G H0 HD HL HR S. revert G H0 HD HL HR.
    induction S as [w | m w u v Ed _ IH]; intros G H0 HD HL HR Ep.
    - destruct (HR w (St_refl _ _ _)) as (R1 & R2).
      exact (proj2 (H_NOIN w G H0 R1 R2 HD HL) yf Ep).
    - destruct (HR w (St_refl _ _ _)) as (R1 & R2).
      destruct (proj1 (H_NOIN w G H0 R1 R2 HD HL) u Ed) as (U1 & U2 & U3).
      apply (IH (proj1 (H_GZ w G) u Ed) U1 U2 U3); [| exact Ep].
      intros v0 Sv0. exact (HR v0 (St_step _ _ _ _ _ Ed Sv0)).
  Qed.
  Hypothesis H_more : forall NIs NOs WN TOT0 NIb NOb dI dO V W,
    0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
    pinv NIs NOs WN TOT0 V -> More dI dO V W -> NIb = NIs + dI -> NOb = NOs + dO ->
    arr_len (ic_input (w_c W)) = NIb -> arr_len (ic_outbuf (w_c W)) = NOb ->
    ic_next_in (w_c W) + ic_avail_in (w_c W) = NIb -> ic_next_out (w_c W) + ic_avail_out (w_c W) = NOb ->
    ic_next_in (w_c W) = ic_next_in (w_c V) -> ic_next_out (w_c W) = ic_next_out (w_c V) ->
    (forall i, 0 <= i < NIb -> 0 <= arr_get (ic_input (w_c W)) i < 256) ->
    (forall i, 0 <= i < NOb -> 0 <= arr_get (ic_outbuf (w_c W)) i < 256) ->
    pinv NIb NOb WN TOT0 W.

  Lemma KEEP_trans : forall a b c, KEEP a b -> KEEP b c -> KEEP a c.
  Proof.
    intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7) (B1 & B2 & B3 & B4 & B5 & B6 & B7).
    repeat split; congruence.
  Qed.

  Lemma KEEP_steps : forall w v, Steps ivar_slow NF w v -> FMT w -> is_wbits (w_s w) = WB -> KEEP w v.
  Proof.
    intros w v H. induction H as [w | w u v Ed _ IH]; intros G Hb; [repeat split|].
    pose proof (proj1 (H_KEEP w G Hb) u Ed) as K.
    apply (KEEP_trans w u v K). apply IH; [exact (proj1 (H_GZ w G) u Ed)|].
    destruct K as (K1 & _). rewrite K1. exact Hb.
  Qed.

  Theorem call_rel : forall s zs inb A B ao ans s1 zr asked n ym yf,
    SI s -> inflateStateCheck s = false -> zsok zs -> is_wbits s = WB ->
    0 <= A -> A + zlength inb <= zlength F -> firstn (length inb) (skipn (Z.to_nat A) F) = inb ->
    zlength F < rt_bud -> 0 <= ao -> B + ao <= Rz -> 0 <= B <= zlength x ->
    (is_wsize s = 0 \/ is_wsize s = 2 ^ WB) -> (0 < B -> is_wsize s = 0 -> is_mode s = LENGTH \/ is_mode s = DONE) ->
    StepsN ivar_slow NF n (call_start s (zcb A B zs)) ym -> dispatch ivar_slow NF ym = ALeave yf -> RMin A B yf zf ->
    inflate_p ivar_slow ans s (mkZCall (map (fun v => v mod 256) inb) ao zs) fl = ((s1, zr), asked) ->
    (is_window_blk s <> None \/ ans <> None \/ asked = None) ->
    FutOK D NF (call_start s (zcb A B zs)) ->
    SI s1 /\ zret_ok zr /\ is_mode s1 <> MEM /\ 0 <= zr_consumed zr <= zlength inb
    /\ (is_window_blk s <> None -> is_window_blk s1 <> None)
    /\ (asked <> None -> exists b g, ans = Some (b, g) /\ is_window_blk s1 = Some b)
    /\ ((zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ zr_output zr = skipn (Z.to_nat B) x
         /\ B + zlength (zr_output zr) = zlength x
        \/ ((zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ 0 <= zr_consumed zr <= zlength inb
            /\ zr_output zr = firstn (length (zr_output zr)) (skipn (Z.to_nat B) x)
            /\ B + zlength (zr_output zr) <= zlength x
            /\ (is_wsize s1 = 0 \/ is_wsize s1 = 2 ^ WB)
            /\ (0 < B + zlength (zr_output zr) -> is_wsize s1 = 0 -> is_mode s1 = LENGTH \/ is_mode s1 = DONE)
            /\ (B + zlength (zr_output zr) = zlength x
                \/ FutOK D NF (call_start s1 (zcb (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr)))
                   /\ exists n1 y1m y1f,
                        StepsN ivar_slow NF n1
                          (call_start s1 (zcb (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr))) y1m
                        /\ dispatch ivar_slow NF y1m = ALeave y1f
                        /\ RMin (A + zr_consumed zr) (B + zlength (zr_output zr)) y1f zf))).
  Proof.
    intros s zs inb A B ao ans s1 zr asked n ym yf HSI Hck Hzs Hwb HA HAF Hpre HF Hao HBao HB Hws HwsB SN Ed R Ep
      Hwin HFy0.
    set (zc := mkZCall (map (fun v => v mod 256) inb) ao zs) in *.
    set (V0 := call_start s zc).
    set (y0 := call_start s (zcb A B zs)) in *.
    set (NIs := zlength inb). set (NIb := zlength F - A). set (NOb := Rz - B).
    set (WN := arr_len (is_window s)). set (TOT0 := zs_total_out zs).
    pose proof (zlength_nonneg inb) as Hi0.
    assert (HRz' := HRz).
    (* the call's start and its big twin's start *)
    assert (Zc : zcall_ok zc).
    { apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; lia | lia | exact Hzs]. }
    assert (Zb : zcall_ok (zcb A B zs)).
    { apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map, zlen_skipn; lia | lia | exact Hzs]. }
    assert (RI0 : RIz NIs ao WN TOT0 V0).
    { pose proof (H_entry s zc HSI Zc) as H. unfold zc in H. cbn [zc_input zc_avail_out zc_strm] in H.
      rewrite zlen_map in H. exact H. }
    assert (RIb : RIz NIb NOb WN TOT0 y0).
    { pose proof (H_entry s (zcb A B zs) HSI Zb) as H. unfold zcb in H. cbn [zc_input zc_avail_out zc_strm] in H.
      rewrite zlen_map, zlen_skipn in H by lia. exact H. }
    set (dI := NIb - NIs). set (dO := NOb - ao).
    assert (M0 : More dI dO V0 y0).
    { unfold dI, dO, NIb, NIs, NOb, V0, y0, zc, zcb.
      replace (zlength F - A - zlength inb)
        with (zlength (map (fun v => v mod 256) (skipn (Z.to_nat A) F)) - zlength (map (fun v => v mod 256) inb))
        by (rewrite !zlen_map, zlen_skipn; lia).
      apply more_start.
      - rewrite length_map, firstn_map, Hpre. reflexivity.
      - lia.
      - rewrite zlen_map, zlen_skipn; lia.
      - lia. }
    (* the call's loop *)
    rewrite (inflate_p_unf ivar_slow ans s zc fl Hck) in Ep. change (call_start s zc) with V0 in Ep.
    destruct (inf_loop ivar_slow fl V0) as [stop V'] eqn:EL. cbv beta iota in Ep.
    pose proof RI0 as (PI0 & G0 & PH0 & PC0).
    assert (HIC : forall Vm W w1, Steps ivar_slow NF V0 Vm -> More dI dO Vm W -> dispatch ivar_slow fl W = ALeave w1 ->
                    IC6 (w_c W) (w_c w1)).
    { intros Vm W w1 SVm MW EW.
      destruct (RIz_steps H_GZ H_PH H_PHC _ _ _ _ _ _ SVm RI0) as (PIm & Gm & _ & _).
      assert (Wb0' : is_wbits (w_s V0) = WB) by (unfold V0; rewrite cs_wbits; exact Hwb).
      destruct (KEEP_steps V0 Vm SVm G0 Wb0') as (Km1 & _).
      assert (GW : FMT W) by exact (FMT_state Vm W (mo_s _ _ _ _ MW) Gm).
      assert (WbW : is_wbits (w_s W) = WB) by (rewrite (mo_s _ _ _ _ MW), Km1; exact Wb0').
      destruct (H_KEEPf W GW WbW w1 EW) as (_ & K2 & _ & K4 & K5 & K6 & K7).
      destruct (pinv_rng3 _ _ _ _ _ PIm) as (Rm1 & Rm2 & Rm3).
      destruct (H_OFf W ltac:(rewrite (mo_have _ _ _ _ MW); pose proof (mo_dI _ _ _ _ MW); lia)
                         ltac:(rewrite (mo_left _ _ _ _ MW); pose proof (mo_dO _ _ _ _ MW); lia)
                         ltac:(rewrite (mo_s _ _ _ _ MW); exact Rm3) w1 EW) as (_ & O2).
      unfold IC6. repeat split; assumption. }
    destruct (call_coreF fl H_GZ H_PRE NIs ao WN TOT0 dI dO V0 y0 n ym yf stop V' PI0 G0 M0 SN Ed HIC EL) as (Hst & CC).
    subst stop. cbv beta iota in Ep. rewrite (inf_leave_p_nf ans fl V' Hfl) in Ep.
    pose proof PI0 as ((HIs & HOs) & _).
    destruct (loop_answers ivar_slow fl NIs ao WN TOT0 HIs HOs V0 PI0)
      as (k & vm & SNv & _ & [(yv & Ev & El) | (rc & yv & Ev & El)]); rewrite EL in El; [| discriminate El].
    injection El as Ey. subst yv.
    pose proof (StepsN_Steps _ _ _ _ _ SNv) as SvF.
    assert (Sv : Steps ivar_slow NF V0 vm) by exact (steps_fl_nf fl _ _ SvF).
    assert (RIv : RIz NIs ao WN TOT0 vm) by exact (RIz_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Sv RI0).
    pose proof RIv as (PIv & Gv & PHv & PCv).
    (* wbits and the window along the call's run *)
    assert (Wb0 : is_wbits (w_s V0) = WB) by (unfold V0; rewrite cs_wbits; exact Hwb).
    assert (Kv : KEEP V0 vm) by exact (KEEP_steps V0 vm Sv G0 Wb0).
    assert (Wbv : is_wbits (w_s vm) = WB) by (destruct Kv as (K1 & _); rewrite K1; exact Wb0).
    destruct (H_KEEPf vm Gv Wbv V' Ev) as (KV1 & _).
    assert (WbV : is_wbits (w_s V') = WB) by (rewrite KV1; exact Wbv).
    assert (WV : WinEq V0 V') by exact (WinEq_trans _ _ _ (Win_steps H_WIN _ _ Sv) (H_WINf vm V' Ev)).
    destruct WV as (_ & WV2 & WV3 & _).
    assert (Wsz : is_wsize (w_s V') = is_wsize s) by (rewrite WV3; exact (proj2 (win_start s zc))).
    assert (Wbk : is_window_blk (w_s V') = is_window_blk s) by (rewrite WV2; exact (proj1 (win_start s zc))).
    (* the leave *)
    destruct (H_leave _ _ _ _ vm V' ans s1 zr asked RIv Wbv Ev Ep) as (SI1 & ZR1).
    destruct (dispatch_ok ivar_slow fl NIs ao WN TOT0 HIs HOs vm PIv) as (_ & APv). rewrite Ev in APv.
    destruct APv as (LRV & _).
    destruct (LR_regs _ _ _ _ _ LRV) as (Rn0 & Rh0 & Rnh & Rp0 & Rl0 & Rpl). unfold NIs in Rnh.
    pose proof (end_out A B yf R HB) as (O1 & O2 & O3 & O4 & O5).
    assert (MV : is_mode (w_s V') <> BAD /\ is_mode (w_s V') <> MEM /\ is_mode (w_s V') <> SYNC).
    { destruct CC as [M' | (Vm & W & _ & _ & _ & _ & _ & _ & (m & pm & SNp & Ep') & _)].
      - rewrite <- (mo_s _ _ _ _ M'), O5. exact ZS1.
      - split; [intros X; exact (ends_bad_ok NF (partner dI dO W V') m pm yf (or_introl X) SNp Ep' O4)|].
        split; [intros X; exact (ends_bad_ok NF (partner dI dO W V') m pm yf (or_intror (or_introl X)) SNp Ep' O4)|].
        intros X; exact (ends_bad_ok NF (partner dI dO W V') m pm yf (or_intror (or_intror X)) SNp Ep' O4). }
    assert (Hs1 : is_mode s1 <> MEM).
    { apply (inf_leave_mem2 ans NF V' s1 zr asked Ep (proj1 (proj2 MV))). rewrite Wbk. exact Hwin. }
    destruct (inf_leave_fields ans NF V' s1 zr asked Ep Hs1 (proj1 (proj2 MV))) as (L1 & L2 & L3 & L4).
    split; [exact SI1|]. split; [exact ZR1|]. split; [exact Hs1|].
    split; [rewrite L1; clear - rtbud_ge__ Rn0 Rnh Rh0; lia|].
    destruct (leave_keep ans NF V' s1 zr asked Ep Hs1) as (_ & _ & _ & _ & LK5 & LK6).
    split; [intros Hw; rewrite (LK5 ltac:(rewrite Wbk; exact Hw)), Wbk; exact Hw|].
    split; [exact LK6|].
    destruct CC as [M' | (Vm & W & SVm & EVm & MW & PIm & Gm & HW & (m & pm & SNp & Ep') & HPv & DPW)].
    { (* the call reached its twin's end *)
      left. exact (call_end A B ans s1 zr asked V' yf dI dO HB R M' Ep Hs1). }
    (* the call left starved, after a trip from Vm *)
    pose proof (end_unique ivar_slow fl k V0 vm Vm SNv ltac:(intros z; rewrite Ev; discriminate) SVm
                  ltac:(intros z; rewrite EVm; discriminate)) as <-.
    set (P := partner dI dO W V') in *.
    assert (Rv : ir_ret (w_r vm) = Z_OK).
    { pose proof PIv as (_ & _ & _ & (XR & _) & _). destruct XR as [XR | XB]; [exact XR|].
      exfalso. rewrite (disp_bad fl vm XB) in Ev. injection Ev as EV. apply (proj1 MV). rewrite <- EV. exact XB. }
    destruct (pinv_rng3 _ _ _ _ _ PIv) as (Rv1 & Rv2 & Rv3).
    destruct (H_OFf vm Rv1 Rv2 Rv3 V' Ev) as (Pv & Bv).
    destruct (H_RET vm V' Ev Rv) as [(RO & RnD) | [(RD & RE) | RB]]; [| | exfalso; exact (proj1 MV (proj1 RB))].
    2: { (* a leave at DONE: the partner leaves at once with Z_STREAM_END, against the anchor's Z_OK *)
      exfalso. assert (MP : is_mode (w_s P) = DONE) by exact RD.
      pose proof (StepsN_leave_start NF m P pm _ SNp (disp_done NF P MP)) as ->.
      rewrite (disp_done NF P MP) in Ep'. injection Ep' as Eyf.
      rewrite <- Eyf in O4. cbn [w_r wset_r irset_ret ir_ret] in O4. clear - rtbud_ge__ O4. cbv in O4. discriminate O4. }
    (* ret OK: the middle outcome, by call_mid *)
    right.
    assert (Gy0 : FMT y0) by exact (proj1 (proj2 RIb)).
    assert (Wby0 : is_wbits (w_s y0) = WB) by (unfold y0; rewrite cs_wbits; exact Hwb).
    destruct (cs_ic s (zcb A B zs)) as (Iy1 & Iy2 & Iy3 & Iy4 & Iy5 & Iy6).
    fold y0 in Iy1, Iy2, Iy3, Iy4, Iy5, Iy6. unfold zcb in Iy1, Iy2, Iy4, Iy6.
    cbn [zc_input zc_avail_out] in Iy1, Iy2, Iy4, Iy6.
    rewrite zlen_map, zlen_skipn in Iy4 by lia.
    destruct (cs_ic s zc) as (_ & _ & Iv3 & _ & Iv5 & _). fold V0 in Iv3, Iv5.
    destruct Kv as (_ & _ & _ & Kv4 & _ & Kv6 & _).
    assert (Wf : ic_input (w_c W) = ic_input (w_c y0) /\ arr_len (ic_outbuf (w_c W)) = arr_len (ic_outbuf (w_c y0))
                 /\ ic_next_in (w_c W) = ic_next_in (w_c y0) /\ ic_avail_in (w_c W) = ic_avail_in (w_c y0)
                 /\ ic_next_out (w_c W) = ic_next_out (w_c y0) /\ ic_avail_out (w_c W) = ic_avail_out (w_c y0)).
    { destruct HW as [SW | (um & w0 & Su & Du & _ & _ & _)].
      - destruct (KEEP_steps y0 W SW Gy0 Wby0) as (_ & K2 & K3 & K4 & K5 & K6 & K7).
        repeat split; assumption.
      - assert (GW : FMT W) by exact (FMT_state vm W (mo_s _ _ _ _ MW) Gv).
        assert (WbW : is_wbits (w_s W) = WB) by (rewrite (mo_s _ _ _ _ MW); exact Wbv).
        destruct (proj1 (H_KEEP W GW WbW) um Du) as (_ & J2 & J3 & J4 & J5 & J6 & J7).
        destruct (KEEP_steps y0 um Su Gy0 Wby0) as (_ & K2 & K3 & K4 & K5 & K6 & K7).
        repeat split; congruence. }
    destruct Wf as (Wf1 & Wf2 & Wf3 & Wf4 & Wf5 & Wf6).
    assert (HLw : ic_input (w_c W) = arr_of_list (map (fun v => v mod 256) (skipn (Z.to_nat A) F)))
      by (rewrite Wf1; exact Iy1).
    assert (HLo : arr_len (ic_outbuf (w_c W)) = Rz - B) by (rewrite Wf2; exact Iy2).
    assert (Z0v : Z0 vm) by exact (proj2 (proj2 (OF_steps H_OF _ _ _ _ V0 vm PI0 Sv)) (Z0_start s zc)).
    assert (Hy0 : forall v, Steps ivar_slow NF y0 v -> RIz NIb NOb WN TOT0 v)
      by (intros v Sv0; exact (RIz_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Sv0 RIb)).
    assert (PIW : pinv NIb NOb WN TOT0 W).
    { destruct HW as [SW | (um & w0 & Su & Du & _ & _ & _)]; [exact (proj1 (Hy0 W SW))|].
      refine (H_more NIs ao WN TOT0 NIb NOb dI dO vm W _ _ PIv MW _ _ _ _ _ _ _ _ _ _).
      - unfold NIb. clear - rtbud_ge__ HA HAF HF Hi0. lia.
      - unfold NOb. clear - rtbud_ge__ HB HBao Hao HRz. lia.
      - unfold dI. ring.
      - unfold dO. ring.
      - rewrite HLw, arr_len_of_list, zlen_map, zlen_skipn by (clear - rtbud_ge__ HA HAF Hi0; lia). reflexivity.
      - rewrite HLo. reflexivity.
      - rewrite Wf3, Wf4, Iy3, Iy4. unfold NIb. ring.
      - rewrite Wf5, Wf6, Iy5, Iy6. unfold NOb. ring.
      - rewrite Wf3, Iy3, Kv4, Iv3. reflexivity.
      - rewrite Wf5, Iy5, Kv6, Iv5. reflexivity.
      - intros i _. rewrite HLw. apply aol_mod_range.
      - intros i Hi. rewrite (mo_outbuf _ _ _ _ MW).
        destruct (Z_lt_le_dec i (ir_put (w_r vm))) as [Hl | Hg].
        + apply (LR_outb _ _ _ _ _ (proj1 (proj2 PIv))).
          destruct (LR_regs _ _ _ _ _ (proj1 (proj2 PIv))) as (_ & _ & _ & Vp0 & Vl0 & Vpl).
          clear - rtbud_ge__ Hi Hl Vp0 Vl0 Vpl. lia.
        + rewrite (Z0v i Hg). lia. }
    assert (ZW : Z0 W).
    { destruct HW as [SW | (um & w0 & Su & Du & _ & _ & _)].
      - exact (proj2 (proj2 (OF_steps H_OF _ _ _ _ y0 W (proj1 RIb) SW)) (Z0_start s (zcb A B zs))).
      - intros i Hi. rewrite (mo_outbuf _ _ _ _ MW). apply Z0v. rewrite (mo_put _ _ _ _ MW) in Hi. exact Hi. }
    (* the partner's pinv: its phase disjunction *)
    pose proof (H_partner NIs ao WN TOT0 NIb NOb dI dO vm W V' PIv MW PIW Ev RO) as PIP. fold P in PIP.
    pose proof PIP as (_ & LRP & _ & (_ & _ & XP) & _).
    unfold P, partner in XP. cbn [w_r w_s ir_out ir_left ir_put] in XP.
    assert (XV : ir_out (w_r V') - ir_left (w_r V') = ir_put (w_r V')
                 \/ (ir_out (w_r V') = ir_left (w_r V') /\ CHECK <= is_mode (w_s V'))).
    { destruct XP as [X | (X1 & X2)]; [left; lia | right; split; [lia | exact X2]]. }
    destruct (leave_keep ans NF V' s1 zr asked Ep Hs1) as (LK1 & _).
    rewrite Wsz, WbV in LK1. rewrite (shl32_1_pow WB ltac:(lia)) in LK1.
    pose proof (pow_pos_le WB ltac:(lia)) as PWB.
    (* a call from LENGTH or DONE at wsize 0 leaves from its start and writes nothing *)
    assert (Post : is_wsize s = 0 -> is_mode s = LENGTH \/ is_mode s = DONE ->
                   vm = V0 /\ ir_put (w_r V') = 0 /\ ir_out (w_r V') = ir_left (w_r V')).
    { intros H0 Hpost.
      assert (Mv0 : is_mode (w_s V0) = LENGTH \/ is_mode (w_s V0) = DONE).
      { unfold V0. rewrite cs_mode; [exact Hpost|]. destruct Hpost as [X | X]; rewrite X; discriminate. }
      pose proof (post_start fl V0 vm V' Mv0 SvF Ev (proj1 MV)) as Evm.
      assert (P0 : ir_put (w_r V') = 0) by (rewrite Pv, Evm; unfold V0; apply cs_put).
      split; [exact Evm|]. split; [exact P0|]. destruct XV as [X | (X & _)]; [clear - rtbud_ge__ X P0; lia | exact X]. }
    assert (HwB : 0 < B -> is_wsize s1 <= is_wsize (w_s y0)).
    { intros HBp. assert (Wy0 : is_wsize (w_s y0) = is_wsize s) by exact (proj2 (win_start s (zcb A B zs))).
      rewrite Wy0, LK1.
      destruct Hws as [H0 | H32].
      - destruct (Post H0 (HwsB HBp H0)) as (_ & _ & OL).
        assert (LN : LNx NF V' = false) by (unfold LNx; rewrite Wsz, H0, OL, !Z.eqb_refl; reflexivity).
        rewrite LN. apply Z.le_refl.
      - rewrite H32. destruct (LNx NF V'); cbn; try destruct (2 ^ WB =? 0); clear - rtbud_ge__ PWB; lia. }
    assert (Zn : zcall_ok (zcb (A + ir_next (w_r V')) (B + ir_put (w_r V')) (zr_strm zr))).
    { unfold zcb.
      apply zcall_ok_mk;
        [apply Forall_mod256
        | rewrite zlen_map, zlen_skipn by (clear - rtbud_ge__ HA HAF Rn0 Rnh Rh0 Hi0; lia); clear - rtbud_ge__ HA HF Rn0; lia
        | clear - rtbud_ge__ HB HBao Hao HRz Rp0 Rpl Rl0; lia |].
      exact (zret_ok_zsok zr ZR1). }
    pose proof (H_entry s1 _ SI1 Zn) as RI1.
    (* I4a: the partner's distance bound *)
    assert (HFP : FutOK D NF P).
    { destruct DPW as [DRP | SyP];
        [| intros v Sv'; destruct (HPv v Sv') as [-> | Sy]; [exact (HFy0 P SyP) | exact (HFy0 v Sy)]].
      assert (HRW : is_mode (w_s W) <> LIT -> RestOK D (dispatch ivar_slow NF) W).
      { intros NL. destruct HW as [SW | (um & w0 & Su & Du & Sw0 & Lw0 & Dw0)].
        - exact (proj2 (HFy0 W SW) NL).
        - intros u' Hu'. rewrite Du in Hu'. destruct Hu' as [Hu' | Hu']; [| discriminate Hu']. injection Hu' as <-.
          exact (proj2 (HFy0 w0 Sw0) Lw0 um (or_introl Dw0)). }
      assert (EmW : is_mode (w_s W) = is_mode (w_s vm)) by (rewrite (mo_s _ _ _ _ MW); reflexivity).
      assert (EmP : is_mode (w_s P) = is_mode (w_s V')) by reflexivity.
      assert (NLV : is_mode (w_s V') = LIT \/ is_mode (w_s vm) <> LIT).
      { destruct (Z.eq_dec (is_mode (w_s vm)) LIT) as [L | L]; [left; exact (lit_leave fl vm V' L Ev) | right; exact L]. }
      assert (HRP : is_mode (w_s V') <> LIT -> RestOK D (dispatch ivar_slow NF) P).
      { intros NL u' Hu'. rewrite DRP in Hu'. apply HRW; [| exact Hu']. rewrite EmW.
        destruct NLV as [L | L]; [contradiction | exact L]. }
      intros v Sv'. destruct (HPv v Sv') as [-> | Sy].
      - split.
        + intros Hm. rewrite EmP in Hm.
          assert (NL : is_mode (w_s V') <> LIT) by (rewrite Hm; cbv; discriminate).
          pose proof (HRP NL) as R1.
          destruct (dispatch ivar_slow NF P) as [[] p1 | p1 | rc p1] eqn:EP.
          * destruct (match_trip_offset NF _ p1 ltac:(rewrite EmP; exact Hm) (or_introl EP)) as (Eo & Mo).
            destruct (R1 p1 (or_introl EP)) as (NB & Lo). rewrite <- Eo. apply Lo.
            destruct Mo as [X | [X | X]]; [right; exact X | left; exact X | contradiction].
          * destruct (match_trip_offset NF _ p1 ltac:(rewrite EmP; exact Hm) (or_intror EP)) as (Eo & Mo).
            destruct (R1 p1 (or_intror EP)) as (NB & Lo). rewrite <- Eo. apply Lo.
            destruct Mo as [X | [X | X]]; [right; exact X | left; exact X | contradiction].
          * exfalso. exact (match_trip_noret NF _ rc p1 ltac:(rewrite EmP; exact Hm) EP).
        + intros NL. rewrite EmP in NL. exact (HRP NL).
      - exact (HFy0 v Sy). }
    destruct (call_mid NIs ao NIb NOb _ _ WN TOT0 _ _ y0 n ym yf A B dI dO vm W V' m pm ans s1 zr asked
                HA HB HwB Hy0 SN Ed R Ev MW RIv PIW ZW RO WbV HW SNp Ep' HPv Ep Hs1 HLw HLo RI1 HFP)
      as (Q1 & Q2 & Q3 & Q4 & Q5 & QE).
    split; [exact Q5|]. split; [rewrite Q1; clear - rtbud_ge__ Rn0 Rnh Rh0; lia|].
    split; [exact Q3|].
    split; [clear - rtbud_ge__ Q2 Q4; lia|].
    (* the window size at the next boundary *)
    split.
    { rewrite LK1. destruct Hws as [H0 | H32]; [rewrite H0 | rewrite H32]; destruct (LNx NF V'); cbn; try destruct (2 ^ WB =? 0); clear - rtbud_ge__ PWB; lia. }
    split.
    { rewrite Q2. intros Hp H1. rewrite L4. rewrite LK1 in H1.
      assert (LN : LNx NF V' = false).
      { destruct (LNx NF V'); [| reflexivity]. exfalso.
        destruct Hws as [X | X]; rewrite X in H1; cbn in H1; try destruct (2 ^ WB =? 0); clear - rtbud_ge__ H1 PWB; lia. }
      rewrite LN in H1.
      destruct (Z.lt_ge_cases 0 B) as [HBp | HB0].
      - destruct (Post H1 (HwsB HBp H1)) as (Evm & _ & _).
        assert (Mv0 : is_mode (w_s V0) = LENGTH \/ is_mode (w_s V0) = DONE).
        { pose proof (HwsB HBp H1) as Hpost. unfold V0. rewrite cs_mode; [exact Hpost|].
          destruct Hpost as [X | X]; rewrite X; discriminate. }
        rewrite Evm in Ev. exact (post_leave_mode fl V0 V' Mv0 Ev).
      - assert (Hb : 0 < ir_put (w_r V')) by (clear - rtbud_ge__ Hp HB0 HB; lia).
        assert (OL : ir_out (w_r V') = ir_left (w_r V')).
        { destruct (Z.eqb_spec (ir_out (w_r V')) (ir_left (w_r V'))) as [OL | OL]; [exact OL|]. exfalso.
          destruct (Z.ltb_spec (is_mode (w_s V')) BAD) as [MB | MB].
          - revert LN. unfold LNx. rewrite Wsz, H1, (proj2 (Z.eqb_neq _ _) OL), (proj2 (Z.ltb_lt _ _) MB).
            change (negb (Z_NO_FLUSH =? Z_FINISH)) with true. rewrite orb_true_r. cbn. discriminate.
          - pose proof (LR_mode _ _ _ _ _ LRV) as HM. destruct MV as (M1 & M2 & M3).
            clear - rtbud_ge__ HM MB M1 M2 M3. unfold BAD, MEM, SYNC, HEAD in *. lia. }
        destruct XV as [X | (_ & XC)]; [clear - rtbud_ge__ X OL Hb; lia|].
        pose proof (H_PHCf NIs ao WN TOT0 vm PIv Gv PCv V' Ev) as PCV.
        assert (MC : is_mode (w_s V') <> CHECK) by (intros MC; pose proof (PCV MC) as HC; clear - rtbud_ge__ HC OL Hb; lia).
        pose proof (LR_mode _ _ _ _ _ LRV) as HM. destruct MV as (M1 & M2 & M3).
        clear - rtbud_ge__ HM XC MC M1 M2 M3. unfold CHECK, LENGTH, DONE, BAD, MEM, SYNC, HEAD in *. lia. }
    rewrite Q1, Q2. destruct QE as [QE | (HFn & n1 & y1m & y1f & S1 & E1 & R1)]; [left; exact QE | right].
    split; [exact HFn|]. exists n1, y1m, y1f. split; [exact S1|]. split; [exact E1|].
    rewrite (Z.add_comm A), (Z.add_comm B). exact R1.
  Qed.
End Call.

End RtBudS.
