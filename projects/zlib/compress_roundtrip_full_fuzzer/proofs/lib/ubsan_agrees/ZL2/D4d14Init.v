(** * ZL2.D4d14Init —        D4d, the 1.4 arm at the stream's first step: from deflateInit2's state, a harness step
      over the 1.4 twin ends as the 1.3.1 step does (same exit, same bytes), for the four classes.

    OWNER: g-residue (          ; mmap-port        ask). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [twin_init]: D4d14's [twin_run], with the first call taken from a start predicate [InvS] (its own per-call facts
      [HCS]) and [twin_run] from the state after it.  The arm can happen on the first call (a raw Z_FINISH step whose
      empty last block fills the room exactly); its state after the call is an [Inv] state, so [HF] applies.
    - [init_step_ends14] and [sf0 / l0 / h / r_init_ends14]: D4dInit / D4dInitCls's first steps over the twin, with
      D4d14's StepOut14; the [_c] forms at D4d14Twin's candidate twin. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.DfArm plain_halts.RtSession plain_halts.DhPre plain_halts.DrFill plain_halts.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open ubsan_agrees.J2M2.M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2KitHR ubsan_agrees.J2M2.M2KitHRK ubsan_agrees.J2M2.M2FaceHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dHC
  ubsan_agrees.ZL2.D4dSF0 ubsan_agrees.ZL2.D4dL0 ubsan_agrees.ZL2.D4dHR ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.D4d14Twin ubsan_agrees.ZL2.D4dInit ubsan_agrees.ZL2.D4dInitCls.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Twin.
Variable deflate14 : Z -> DSt -> DfOut.
Hypothesis Htw : TW deflate14.

Section Run.
Variable Inv Inv0 InvS : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis HC : forall s extra c s1, Inv s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  Inv s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1).
Hypothesis HCS : forall s extra c s1, InvS s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
  (extra <> [] \/ fl = Z_FINISH) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  Inv s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1).
Hypothesis HF : forall s, Inv s -> d_status s = FINISH_STATE -> zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0.

Theorem twin_init : forall fuel s extra x s' o, InvS s -> Forall (fun b => 0 <= b < 256) extra ->
  zs_in (d_strm s) = [] -> (extra <> [] \/ fl = Z_FINISH) ->
  rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o) ->
  exists s'', rt_dstep14 deflate14 fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s'', o)
    /\ (s'' = s' \/ (x = DXEnd /\ s' = setD_lastflush Z_FINISH (next_call_rt s'' [] R))).
Proof using deflate14 Htw Inv Inv0 InvS fl R HR HC HCS HF.
  intros fuel s extra x s' o Is Hex Hin Hpc E.
  destruct fuel as [|n]; [discriminate E|].
  cbn [rt_dstep rt_dstep14] in E |- *.
  set (din := zs_in (d_strm s) ++ extra) in *.
  destruct (Htw fl (next_call_rt s din R)) as [Ew | (Ef & t1 & lf & E1 & E2 & Hs & Hb & Hw)].
  - (* the same call *)
    destruct (deflate_ret fl (next_call_rt s din R)) as (c & t1 & Ed).
    destruct (HCS s extra c t1 Is Hex Hin Hpc Ed) as (It1 & (k & Ek)).
    assert (Eu : skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm t1)))) din = zs_in (d_strm t1) ++ []).
    { rewrite app_nil_r. unfold din. rewrite Ek. apply used_rest. }
    unfold rt_dcall in E. unfold rt_dcall14. rewrite Ew. rewrite Ed in E |- *.
    cbv beta iota zeta in E |- *.
    destruct (chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code);
      cbn [rbind] in E |- *; try discriminate E.
    destruct (c =? RZ_STREAM_END).
    + injection E as <- <- <-. eexists. split; [reflexivity | left; reflexivity].
    + rewrite Eu in E |- *.
      destruct (negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm t1) ++ [])
                && negb (rlen (skipn (length (zs_out (d_strm s))) (zs_out (d_strm t1))) =? R)).
      * injection E as <- <- <-. eexists. split; [reflexivity | left; reflexivity].
      * match type of E with context [if RT_STALL_MAX <? ?st then _ else _] => set (stall' := st) in * end.
        destruct (RT_STALL_MAX <? stall'); [discriminate E|].
        destruct (rt_dstep n t1 (zs_in (d_strm t1) ++ []) fl R stall') as [[[x2 s2] more]| |] eqn:Er;
          cbn [rbind] in E; try discriminate E.
        injection E as <- <- <-.
        destruct (twin_run deflate14 Htw Inv Inv0 fl R HR HC HF n t1 [] stall' x2 s2 more It1 (Forall_nil _)
                    (fun N => False_ind _ (N eq_refl)) Er) as (s3 & E3 & Rel).
        rewrite E3. cbn [rbind]. exists s3. split; [reflexivity | exact Rel].
  - (* the arm, on the first call *)
    destruct (HCS s extra Z_OK t1 Is Hex Hin Hpc E1) as (It1 & (k & Ek)).
    destruct (HF t1 It1 Hs) as (Hi1 & Hl1).
    assert (Eu : skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm t1)))) din = []).
    { unfold din. rewrite Ek, Hi1. exact (used_rest k []). }
    unfold rt_dcall in E. unfold rt_dcall14. rewrite E1 in E. rewrite E2.
    cbv beta iota zeta in E |- *.
    rewrite Ef in E |- *.
    rewrite (chk_ok Z_OK Z_FINISH A19_d_code (or_introl eq_refl)) in E.
    rewrite (chk_ok Z_STREAM_END Z_FINISH A19_d_code (or_intror (or_intror (conj eq_refl eq_refl)))).
    cbn [rbind] in E |- *.
    change (Z_OK =? RZ_STREAM_END) with false in E. change (Z_STREAM_END =? RZ_STREAM_END) with true.
    change (Z_FINISH =? RZ_FINISH) with true in E. cbn [negb andb] in E.
    match type of E with context [if RT_STALL_MAX <? ?st then _ else _] => set (stall' := st) in * end.
    destruct (RT_STALL_MAX <? stall'); [discriminate E|].
    rewrite Eu in E.
    destruct n as [|n]; [discriminate E|].
    cbn [rt_dstep] in E. unfold rt_dcall in E.
    rewrite (fin_next t1 R HR Hs Hl1 Hb Hw) in E.
    cbv beta iota zeta in E.
    rewrite (chk_ok Z_STREAM_END Z_FINISH A19_d_code (or_intror (or_intror (conj eq_refl eq_refl)))) in E.
    cbn [rbind] in E. change (Z_STREAM_END =? RZ_STREAM_END) with true in E.
    injection E as <- <- <-.
    exists (setD_lastflush lf t1). split.
    + cbn [d_strm setD_lastflush next_call_rt setD_strm setZ_availout setZ_in zs_out].
      rewrite skipn_self, app_nil_r. reflexivity.
    + right. split; [reflexivity|]. destruct t1; reflexivity.
Qed.

End Run.

(** *** The first step over the twin, per class *)

Section ClsI14.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

Theorem init_step_ends14 : mbits fl < 8 * R -> forall s extra, InvI J s -> Forall (fun b => 0 <= b < 256) extra ->
  zs_in (d_strm s) = [] -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep14 deflate14 fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 J fl R s' x.
Proof.
  intros HRm s extra Hi Hex Hin Hpc.
  destruct (init_step_ends J fl R HR Hfl JK JV HRm s extra Hi Hex Hin Hpc) as (fuel & x & s1 & o & E & So).
  assert (HC' : forall s extra c s1, InvC J fl s -> Forall (fun b => 0 <= b < 256) extra ->
    (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C J fl s) ->
    deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
    InvC J fl s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1)).
  { intros s0 e0 c0 t0 I0 X0 N0 D0.
    destruct (hc_cls J fl R HR Hfl JK JV s0 e0 c0 t0 I0 X0 N0 D0) as (_ & _ & _ & _ & _ & I1 & _ & _ & K1 & _).
    split; [exact I1 | exact K1]. }
  assert (HCS' : forall s extra c s1, InvI J s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
    (extra <> [] \/ fl = Z_FINISH) ->
    deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
    InvC J fl s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1)).
  { intros s0 e0 c0 t0 I0 X0 N0 P0 D0.
    destruct (hc_init J fl R HR Hfl JK JV s0 e0 c0 t0 I0 X0 N0 P0 D0) as (_ & _ & _ & _ & _ & I1 & _ & _ & K1 & _).
    split; [exact I1 | exact K1]. }
  assert (HF' : forall s, InvC J fl s -> d_status s = FINISH_STATE ->
    zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0).
  { intros s0 (_ & (_ & _ & _ & _ & _ & _ & F & _)) Hs. destruct (F Hs) as (_ & A & B). split; [exact A | exact B]. }
  destruct (twin_init (InvC J fl) (Inv0C J fl) (InvI J) fl R HR HC' HCS' HF' fuel s extra x s1 o Hi Hex Hin Hpc E)
    as (s'' & E' & Rel).
  exists fuel, x, s'', o. split; [exact E'|]. exists s1. split; [exact So | exact Rel].
Qed.

End ClsI14.

(** *** The four classes' first step over the twin *)

Theorem sf0_init_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init wbits t fed -> RtParamsMl.ml_ok t -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep14 deflate14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_SF0 wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hm Hg TOk Hex Hpc.
  assert (Hi : InvI (J_SF0 wbits) t).
  { split; [|exact (sf0_lksI wbits t fed Ho Hm Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho]|]. split; [exact Hm | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  exact (init_step_ends14 (J_SF0 wbits) fl R HR Hfl (jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) HRm t extra Hi Hex
           Hin Hpc).
Qed.

Theorem l0_init_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_init0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  Forall (fun b => 0 <= b < 256) extra -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep14 deflate14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_L0 wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho TOk Hex Hpc.
  destruct (l0_lksI wbits t fed Ho TOk) as (Gs & Lk).
  assert (Hi : InvI (J_L0 wbits) t).
  { split; [|exact Lk]. split; [exists fed; split; [exact Hw | left; exact Ho] | exact Gs]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as ((_ & _ & _ & Ei & _) & _); exact Ei).
  exact (init_step_ends14 (J_L0 wbits) fl R HR Hfl (jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) HRm t extra Hi Hex Hin
           Hpc).
Qed.

Theorem h_init_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init_k Z_HUFFMAN_ONLY wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep14 deflate14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_X HSt Z_HUFFMAN_ONLY wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hg TOk Hex Hpc.
  assert (Hi : InvI (J_X HSt Z_HUFFMAN_ONLY wbits) t).
  { split; [|exact (x_lksI Z_HUFFMAN_ONLY wbits t fed Ho Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  eapply (init_step_ends14 (J_X HSt Z_HUFFMAN_ONLY wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex
    | exact Hin | exact Hpc | (eapply jk_x; first [exact m2_keep_h | exact HR | exact Hfl])
    | (eapply jv_x; exact hst_facts)].
Qed.

Theorem r_init_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init_k Z_RLE wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep14 deflate14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_X RSt Z_RLE wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hg TOk Hex Hpc.
  assert (Hi : InvI (J_X RSt Z_RLE wbits) t).
  { split; [|exact (x_lksI Z_RLE wbits t fed Ho Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  eapply (init_step_ends14 (J_X RSt Z_RLE wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex
    | exact Hin | exact Hpc | (eapply jk_x; first [exact m2_keep_r | exact HR | exact Hfl])
    | (eapply jv_x; exact rst_facts)].
Qed.

End Twin.

(** at the candidate twin *)
Definition sf0_init_ends14_c := sf0_init_ends14 deflate14c tw14c.
Definition l0_init_ends14_c := l0_init_ends14 deflate14c tw14c.
Definition h_init_ends14_c := h_init_ends14 deflate14c tw14c.
Definition r_init_ends14_c := r_init_ends14 deflate14c tw14c.
