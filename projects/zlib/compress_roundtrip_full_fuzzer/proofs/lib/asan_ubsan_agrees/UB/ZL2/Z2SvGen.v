(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2SvGen — IH3 context (iii), the starving-anchor S2 chain, step 4 (pc-inflate,           ;       ).

    After ZL2/Z1fS2l31 (Section S2_31: one_call_end, S2_genF31) and its hand-added S2_genF31_cb2: the session over
    a flush-point prefix F of the frame, anchored at the one call on F, which consumes all of F, writes x and
    answers Z_OK or Z_BUF_ERROR (it starves: the frame goes on past F).
    - [one_call_endS]: that one call's run, and the anchor facts Z2SvCall.call_rel needs (ZS1, ZF2-ZF5);
    - [S2_genS_cb2]: CALLRELS at one anchor [zf] and room [Rz], AOk for every call, and CBS at the end of every
      prefix of the session that has written less than x.
    The section hypotheses are Z1fS2l31's, minus the ones this file does not use (H_partner, H_exit, H_RET,
    H_NOIN, H_LEAVELEN, H_leave, H_init). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2g.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bLeave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fLoopW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2dH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fEnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2SvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2SvSess.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section S2S.
  Context {ptr : Type}.
  Variables (D WB : Z).
  Hypothesis HWB : 0 < WB <= 15.
  Hypothesis HDW : D <= 2 ^ WB.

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
  Hypothesis H_QH : forall NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
    pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> FMT y -> FMT u ->
    MOK D u -> is_mode (w_s y) <> LENGTH -> QHz D a b y u.
  Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
  Hypothesis H_more : forall NIs NOs WN TOT0 NIb NOb dI dO V W,
    0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
    pinv NIs NOs WN TOT0 V -> More dI dO V W -> NIb = NIs + dI -> NOb = NOs + dO ->
    arr_len (ic_input (w_c W)) = NIb -> arr_len (ic_outbuf (w_c W)) = NOb ->
    ic_next_in (w_c W) + ic_avail_in (w_c W) = NIb -> ic_next_out (w_c W) + ic_avail_out (w_c W) = NOb ->
    ic_next_in (w_c W) = ic_next_in (w_c V) -> ic_next_out (w_c W) = ic_next_out (w_c V) ->
    (forall i, 0 <= i < NIb -> 0 <= arr_get (ic_input (w_c W)) i < 256) ->
    (forall i, 0 <= i < NOb -> 0 <= arr_get (ic_outbuf (w_c W)) i < 256) ->
    pinv NIb NOb WN TOT0 W.
  Hypothesis H_RETRET : forall w rc w1, dispatch ivar_slow NF w = ARet rc w1 ->
    rc = Z_NEED_DICT \/ rc = Z_MEM_ERROR \/ rc = Z_STREAM_ERROR.
  Hypothesis H_GZa : forall fl w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1.
  Hypothesis H_PHa : forall fl w, FMT w -> PHz w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHz w1.
  Hypothesis H_PHCa : forall fl NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> PHC w1.
  Hypothesis H_WINa : forall fl w w1, dispatch ivar_slow fl w = ALeave w1 -> WinEq w w1.
  Hypothesis H_OFa : forall fl w, 0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 ->
      ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w).
  Hypothesis H_KEEPa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1.
  Hypothesis H_partnera : forall fl NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
    pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
    dispatch ivar_slow fl Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
    pinv NIb NOb WN TOT0 (partner dI dO W V').
  Hypothesis H_exita : forall fl NIs NOs WNs TOTs NIb NOb WNb TOTb dI dO Vm W V' ans s1 zr asked Lw zc1,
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
  Hypothesis H_RETa : forall fl w w1, dispatch ivar_slow fl w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
    (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
    \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
    \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).

  Variable SI : inflate_state -> Prop.
  Hypothesis H_entry : forall s zc, SI s -> zcall_ok zc ->
    RIz (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc)) (call_start s zc).
  Hypothesis H_leavea : forall fl NI NO WN TOT Vm V' ans s1 zr asked, RIz NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow fl Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SI s1 /\ zret_ok zr.
  Hypothesis H_SI : forall s, SI s -> inflateStateCheck s = false /\ is_wbits s = WB.

  (** The one call on F: it consumes all of F, writes x, answers Z_OK or Z_BUF_ERROR; its last trip leaves at a
      mode below BAD with ret Z_OK. *)
  Theorem one_call_endS : forall (i : istate ptr) (p : ptr) (j : list Z) F x Rz,
    (forall a : ptr * list Z, exists i1 msg rc,
       zs_step i F Rz (Some a) = (i1, zlength F, x, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR)) ->
    SI (ii_x i) -> zsok (ii_z i) -> ii_w i = None ->
    zlength F < rt_bud -> zlength x <= Rz < 2 ^ 64 ->
    exists n ym zf, StepsN ivar_slow NF n (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))) ym
      /\ dispatch ivar_slow NF ym = ALeave zf
      /\ (is_mode (w_s zf) <> BAD /\ is_mode (w_s zf) <> MEM /\ is_mode (w_s zf) <> SYNC)
      /\ ir_next (w_r zf) = zlength F /\ ir_put (w_r zf) = zlength x
      /\ (forall j0, 0 <= j0 < zlength x -> arr_get (ic_outbuf (w_c zf)) j0 = nth (Z.to_nat j0) x 0)
      /\ ir_ret (w_r zf) = Z_OK
      /\ 0 <= ir_next (w_r zf) /\ 0 <= ir_have (w_r zf) < rt_bud /\ 0 <= ir_left (w_r zf).
  Proof.
    intros i p j F x Rz Hdec HSI Hzs Hw HF HRz.
    set (s0 := ii_x i) in *. set (zs0 := ii_z i) in *.
    destruct (H_SI s0 HSI) as (Hck & Hwb).
    pose proof (zlength_nonneg x) as Hx0. pose proof (zlength_nonneg F) as HF0.
    destruct (Hdec (p, j)) as (i1 & msg & rc0 & EZ0 & Hrc0).
    assert (Hok : izc_ok F Rz = true).
    { destruct (izc_ok F Rz) eqn:Ek; [reflexivity|]. exfalso.
      unfold zs_step in EZ0. rewrite Ek in EZ0. cbn [negb] in EZ0. injection EZ0 as _ _ _ ER _.
      rewrite <- ER in Hrc0. clear - rtbud_ge__ Hrc0. cbv in Hrc0. destruct Hrc0 as [X | X]; discriminate X. }
    destruct (zstep_eff i F Rz p j Z_NO_FLUSH Hok) as (ans & s1 & zr & asked & w' & EZ & EP & Hcase).
    rewrite <- (zstep_nf_slow i F Rz (Some (p, j))) in EZ0.
    rewrite EZ in EZ0. injection EZ0 as _ Ecn Eout Erc _.
    assert (Hwin : ans <> None \/ asked = None).
    { destruct Hcase as [(X & _) | [(_ & Ha & _) | (_ & _ & Hk & _)]];
        [exfalso; exact (X Hw) | left; exact Ha | right; exact Hk]. }
    set (zcx := mkZCall (map (fun v => v mod 256) F) Rz zs0).
    change (izc i F Rz) with zcx in EP. change (ii_x i) with s0 in EP.
    set (V0 := call_start s0 zcx).
    set (WN := arr_len (is_window s0)). set (TOT0 := zs_total_out zs0).
    assert (RI0 : RIz (zlength F) Rz WN TOT0 V0).
    { assert (Zc : zcall_ok zcx)
        by (apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; exact HF | clear - rtbud_ge__ Hx0 HRz; lia | exact Hzs]).
      pose proof (H_entry s0 zcx HSI Zc) as H. unfold zcx in H. cbn [zc_input zc_avail_out zc_strm] in H.
      rewrite zlen_map in H. exact H. }
    rewrite (inflate_p_unf ivar_slow ans s0 zcx NF Hck) in EP. change (call_start s0 zcx) with V0 in EP.
    destruct (inf_loop ivar_slow NF V0) as [stop V'] eqn:EL. cbv beta iota in EP.
    pose proof RI0 as (PI0 & G0 & PH0 & PC0). pose proof PI0 as ((HI0 & HO0) & _).
    destruct (loop_answers ivar_slow NF _ _ _ _ HI0 HO0 V0 PI0)
      as (k & vm & SNv & Hall & [(yv & Ev & El) | (rc & yv & Ev & El)]); rewrite EL in El.
    2: { (* the loop returned: an areturn code, never Z_OK / Z_BUF_ERROR *)
      exfalso. injection El as -> Ey. subst yv. cbv beta iota in EP. injection EP as _ Ezr _.
      rewrite <- Ezr in Erc. cbn [zr_rc zret_of_icall] in Erc. rewrite <- Erc in Hrc0.
      destruct (H_RETRET vm rc V' Ev) as [X | [X | X]]; rewrite X in Hrc0; clear - rtbud_ge__ Hrc0; cbv in Hrc0;
        destruct Hrc0 as [Y | Y]; discriminate Y. }
    injection El as Es Ey. subst stop yv. cbv beta iota in EP.
    assert (Sv : Steps ivar_slow NF V0 vm) by exact (StepsN_Steps _ _ _ _ _ SNv).
    assert (RIv : RIz (zlength F) Rz WN TOT0 vm) by exact (RIz_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Sv RI0).
    pose proof RIv as (PIv & Gv & _ & _).
    destruct (dispatch_ok ivar_slow NF _ _ _ _ HI0 HO0 vm PIv) as (_ & APv). rewrite Ev in APv.
    destruct APv as (LRV & _).
    destruct (LR_regs _ _ _ _ _ LRV) as (Rn0 & Rh0 & Rnh & Rp0 & Rl0 & Rpl).
    (* the leave is below MEM *)
    destruct (I4bTrav.PT_dispatch NF _ _ _ _ vm PIv V' Ev) as (_ & PTm & _).
    assert (Hm' : is_mode (w_s V') <> MEM) by (intros E; rewrite E in PTm; exact (Z.lt_irrefl _ PTm)).
    assert (Hs1 : is_mode s1 <> MEM) by exact (inf_leave_mem2 ans NF V' s1 zr asked EP Hm' (or_intror Hwin)).
    destruct (inf_leave_fields ans NF V' s1 zr asked EP Hs1 Hm') as (L1 & L2 & L3 & L4).
    rewrite Ecn in L1. rewrite Eout in L2. rewrite Erc in L3.
    (* ret Z_OK at vm: a trip from BAD leaves with Z_DATA_ERROR *)
    assert (Rv : ir_ret (w_r vm) = Z_OK).
    { pose proof PIv as (_ & _ & _ & (XR & _) & _). destruct XR as [XR | XB]; [exact XR|].
      exfalso. rewrite (disp_bad NF vm XB) in Ev. injection Ev as EV. rewrite <- EV in L3.
      cbn [w_r wset_r irset_ret ir_ret] in L3.
      destruct L3 as [L3 | (_ & L3)]; [| clear - rtbud_ge__ L3; cbv in L3; discriminate L3].
      rewrite L3 in Hrc0. clear - rtbud_ge__ Hrc0. cbv in Hrc0. destruct Hrc0 as [Y | Y]; discriminate Y. }
    destruct (I4bTrav.RET_dispatch_q NF vm V' Ev Rv) as [(RO & RnD & RnB) | [(RD & RE) | (RB & RE)]].
    2: { exfalso. rewrite RE in L3. destruct L3 as [L3 | (_ & L3)]; [| clear - rtbud_ge__ L3; cbv in L3; discriminate L3].
         rewrite L3 in Hrc0. clear - rtbud_ge__ Hrc0. cbv in Hrc0. destruct Hrc0 as [Y | Y]; discriminate Y. }
    2: { exfalso. rewrite RE in L3. destruct L3 as [L3 | (_ & L3)]; [| clear - rtbud_ge__ L3; cbv in L3; discriminate L3].
         rewrite L3 in Hrc0. clear - rtbud_ge__ Hrc0. cbv in Hrc0. destruct Hrc0 as [Y | Y]; discriminate Y. }
    assert (Hpx : zlength x = ir_put (w_r V')) by (rewrite L2, arr_slice_length; clear - rtbud_ge__ Rp0; lia).
    assert (Hnth : forall j0, 0 <= j0 < zlength x -> arr_get (ic_outbuf (w_c V')) j0 = nth (Z.to_nat j0) x 0).
    { intros j0 Hj. rewrite L2. unfold arr_slice. rewrite arr_slice_nat_nth by (clear - rtbud_ge__ Hj Hpx; lia).
      f_equal. clear - rtbud_ge__ Hj. lia. }
    assert (EZC : zcb F Rz 0 0 zs0 = zcx) by (unfold zcb, zcx; rewrite Z.sub_0_r; reflexivity).
    exists k, vm, V'. rewrite EZC.
    split; [exact SNv|]. split; [exact Ev|].
    split.
    { split; [exact RnB|]. split; [exact Hm'|].
      intros E. rewrite E in PTm. clear - rtbud_ge__ PTm. unfold SYNC, MEM in PTm. lia. }
    split; [symmetry; exact L1|]. split; [symmetry; exact Hpx|].
    split; [exact Hnth|]. split; [exact RO|].
    split; [exact Rn0|]. split; [clear - rtbud_ge__ Rh0 Rnh Rn0 HF; lia | exact Rl0].
  Qed.

  (** The session over F, with its call relation, room and boundary invariant at one anchor. *)
  Theorem S2_genS_cb2 : forall (i : istate ptr) (p : ptr) (j : list Z) (F x : list Z) (ops : list (@ziopF ptr)),
    (forall Rz, zlength x <= Rz < 2 ^ 64 -> forall a : ptr * list Z, exists i1 msg rc,
       zs_step i F Rz (Some a) = (i1, zlength F, x, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR)) ->
    SI (ii_x i) -> zsok (ii_z i) -> is_wsize (ii_x i) = 0 -> ii_w i = None ->
    (forall Rz, zlength x <= Rz < 2 ^ 64 -> FutOK D NF (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i)))) ->
    zlength x < 2 ^ 64 ->
    zlength F + 4 < rt_bud ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => zf_fl o <> Z_FINISH) ops ->
    exists zf Rz, CALLRELS F x zf Rz D WB SI /\ zlength x <= Rz < 2 ^ 64 /\ ir_put (w_r zf) = zlength x
      /\ Forall (fun o => AOk x Rz (zf_ao o)) ops
      /\ forall ops1 ops2 (i' : istate ptr) (u codes outs : list Z), ops = ops1 ++ ops2 ->
           zrun ivar_slow i [] ops1 = (i', u, codes, outs) -> zlength outs < zlength x ->
           exists A', CBS F x zf Rz D WB SI i' u A' (zlength outs) /\ A' + zlength u = zlength (zfed ops1).
  Proof.
    intros i p j F x ops Hdec HSI Hzs Hws Hw HB0 Hx31 HF4 Hfed Hao Hbnd Hal Hfl.
    set (M := fold_right Z.max 0 (map zf_ao ops)).
    destruct (fmax_ge (map zf_ao ops)) as (HM & HM0). fold M in HM, HM0.
    pose proof (zlength_nonneg x) as Hx0. pose proof (zlength_nonneg F) as HF0.
    assert (HF : zlength F < rt_bud) by (clear - rtbud_ge__ HF4; lia).
    set (Rz := zlength x + M).
    assert (HRz31 : zlength x <= Rz < 2 ^ 64).
    { unfold Rz. split; [clear - rtbud_ge__ HM0; lia|].
      destruct (fmax_in (map zf_ao ops)) as [E | E]; fold M in E.
      - rewrite E. clear - rtbud_ge__ Hx31. lia.
      - apply in_map_iff in E. destruct E as (o & Eo & Ho). rewrite <- Eo.
        rewrite Forall_forall in Hbnd. exact (Hbnd o Ho). }
    assert (HRz : zlength x <= Rz < 2 ^ 64) by (clear - rtbud_ge__ HRz31; lia).
    destruct (one_call_endS i p j F x Rz (Hdec Rz HRz31) HSI Hzs Hw HF HRz)
      as (n & ym & zf & SN & Ed & ZS1 & ZF2 & ZF3 & ZF4 & ZF5 & Zn & Zh & Zl).
    assert (HCR : CALLRELS F x zf Rz D WB SI).
    { intros fl s zs inb A B ao ans s1 zr asked n0 ym0 yf0 Hfl0.
      exact (call_rel F x zf Rz D WB fl Hfl0 (H_GZa fl) (H_PHa fl) (H_PHCa fl) (H_WINa fl) (H_OFa fl) HWB HDW
               ZS1 ZF2 ZF3 ZF4 ZF5 HRz H_GZ H_PH H_PHC H_WIN H_OF H_PRE H_QH (H_partnera fl) (H_exita fl)
               SI H_entry (H_leavea fl) H_KEEP (H_KEEPa fl) (H_RETa fl) H_more
               s zs inb A B ao ans s1 zr asked n0 ym0 yf0). }
    assert (C0 : CBS F x zf Rz D WB SI i [] 0 0).
    { unfold CBS. split; [exact HSI|]. split; [exact Hzs|]. split; [rewrite Hw; intros X; exfalso; apply X; reflexivity|].
      split; [left; exact Hws|]. split; [intros X; exfalso; clear - rtbud_ge__ X; lia|].
      split; [clear - rtbud_ge__ HF0; lia|]. split; [clear - rtbud_ge__ Hx0; lia|].
      split; [exact (HB0 Rz HRz31)|].
      exists n, ym, zf. split; [exact SN|]. split; [exact Ed|].
      apply rmin_refl; [rewrite ZF3; exact Hx0 | exact Zn | exact Zh | exact Zl]. }
    assert (HAOk : Forall (fun o => AOk x Rz (zf_ao o)) ops).
    { rewrite Forall_forall in Hao |- *. rewrite Forall_forall in HM. intros o Ho. unfold AOk.
      split; [exact (proj1 (Hao o Ho))|]. pose proof (HM (zf_ao o) (in_map _ _ _ Ho)) as H1. unfold Rz. clear - rtbud_ge__ H1. lia. }
    exists zf, Rz. split; [exact HCR|]. split; [exact HRz|]. split; [exact ZF3|]. split; [exact HAOk|].
    intros ops1 ops2 i' u codes outs Eops Erun Hlt.
    rewrite Eops in Hfed, HAOk, Hal, Hfl.
    apply Forall_app in HAOk as [HA1 _]. apply Forall_app in Hal as [Hal1 _]. apply Forall_app in Hfl as [Hfl1 _].
    assert (Hfed1 : exists rest, zfed ops1 ++ rest = F).
    { destruct Hfed as (rest & Er). exists (zfed ops2 ++ rest). rewrite <- Er. unfold zfed.
      rewrite map_app, concat_app, app_assoc. reflexivity. }
    destruct (S2_coreS_cb F x (CBS F x zf Rz D WB SI) (AOk x Rz) (fun fl => fl <> Z_FINISH)
                (STEPS F x zf Rz D WB SI H_SI HF4 HRz HCR)
                i ops1 i' u codes outs C0 Hfed1 HA1 Hal1 Hfl1 Erun Hlt) as (A' & C' & H1).
    exists A'. split; [exact C' | exact H1].
  Qed.
End S2S.

End RtBudS.
