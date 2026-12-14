(** * ZL2.D4d14 —        D4d, the 1.4 arm: a harness step over a 1.4 twin of RT's deflate ends as the 1.3.1 step
      does, with the same exit and the same bytes written.

    OWNER: g-residue (          ;           s1, D4d's 1.4 arm;            DH's 1.4 instance takes an RT deflate 1.4
    twin as a second zops record). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    zlib 1.4 changes deflate() in ONE place (deflate.c 1.4 l.1671-1677, FLUSH_BLOCK): with no room left after a
    last block, 1.3.1 always answers finish_started; 1.4 falls through (the caller answers finish_done) when nothing
    is pending and there is no wrapper trailer to write (wrap 0, a raw stream).  So at Z_FINISH, where 1.3.1's call
    answers Z_OK with the stream complete and the room full, 1.4's call answers Z_STREAM_END; the harness's next call
    (1.3.1 only) takes nothing, writes nothing and answers Z_STREAM_END.

    The twin is a PARAMETER here ([deflate14]); [TW] is what it must satisfy: each call answers what RT's answers, or
    it is that one arm ([TwArm]).  D4d14Twin builds a candidate twin and proves [TW] for it.

    - [twin_run]: along any RT step whose states keep an invariant giving "FINISH_STATE -> no input, no lookahead",
      the twin's step ends with the SAME exit and the SAME bytes; its end state is RT's, or (at DXEnd only) RT's
      end state is the twin's with the room reset and last_flush Z_FINISH ([end_same]: counters, output, status,
      configuration, trees and window all equal).
    - [step_ends14] and the four classes' [*_step_ends14]: D4d's step theorems over the twin, same premises. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.DfArm plain_halts.RtSession plain_halts.DhPre plain_halts.DrFill plain_halts.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open ubsan_agrees.J2M2.M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2KitHR ubsan_agrees.J2M2.M2KitHRK ubsan_agrees.J2M2.M2FaceHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dHC
  ubsan_agrees.ZL2.D4dSF0 ubsan_agrees.ZL2.D4dL0 ubsan_agrees.ZL2.D4dHR.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. RT's call after a complete raw stream: nothing taken, nothing written, Z_STREAM_END *)

Lemma fin_next : forall t R, 1 <= R -> d_status t = FINISH_STATE -> ls_lookahead (d_ls t) = 0 ->
  bw_out (ts_bw (d_ts t)) = [] -> d_wrap t <= 0 ->
  deflate Z_FINISH (next_call_rt t [] R) = DfRet Z_STREAM_END (setD_lastflush Z_FINISH (next_call_rt t [] R)).
Proof.
  intros t R HR Hs Hl Hb Hw.
  destruct t as [cfg st lf wr ts ls strm]. cbn in Hs, Hl, Hb, Hw. subst st.
  assert (ER : Z.eqb R 0 = false) by (apply Z.eqb_neq; lia).
  assert (EW : Z.leb wr 0 = true) by (apply Z.leb_le; exact Hw).
  unfold deflate, deflate_body, deflate_run, next_call_rt.
  (* the BUF_ERROR test is [(no input && RANK FINISH <= RANK old) && false]: andb_false_r, whatever old_flush was *)
  repeat progress (cbn -[dispatch deflate_trailer flush_pending zlib_header gzip_header];
                   rewrite ?Hl, ?Hb, ?ER, ?EW, ?andb_false_r).
  reflexivity.
Qed.

Lemma skipn_self : forall (l : list Z), skipn (length l) l = [].
Proof. induction l as [|a l IH]; [reflexivity | exact IH]. Qed.

(** RT's end state against the twin's: the same but for the room and last_flush *)
Lemma end_same : forall t R, let t' := setD_lastflush Z_FINISH (next_call_rt t [] R) in
  zs_totalin (d_strm t') = zs_totalin (d_strm t) /\ zs_totalout (d_strm t') = zs_totalout (d_strm t)
  /\ zs_out (d_strm t') = zs_out (d_strm t) /\ zs_done (d_strm t') = zs_done (d_strm t)
  /\ zs_adler (d_strm t') = zs_adler (d_strm t) /\ zs_datatype (d_strm t') = zs_datatype (d_strm t)
  /\ d_status t' = d_status t /\ d_cfg t' = d_cfg t /\ d_wrap t' = d_wrap t /\ d_ts t' = d_ts t /\ d_ls t' = d_ls t
  /\ zs_in (d_strm t') = [] /\ zs_availout (d_strm t') = R.
Proof. intros t R. repeat split; reflexivity. Qed.

(** ** 2. The twin, as a parameter *)

Section Twin.
Variable deflate14 : Z -> DSt -> DfOut.

(** the one arm where the twin differs: Z_FINISH, RT answers Z_OK with a finished raw stream and nothing pending,
    the twin answers Z_STREAM_END with that state (last_flush aside) *)
Definition TwArm (f : Z) (t : DSt) : Prop :=
  f = Z_FINISH /\ exists t1 lf, deflate f t = DfRet Z_OK t1 /\ deflate14 f t = DfRet Z_STREAM_END (setD_lastflush lf t1)
  /\ d_status t1 = FINISH_STATE /\ bw_out (ts_bw (d_ts t1)) = [] /\ d_wrap t1 <= 0.

Definition TW : Prop := forall f t, deflate14 f t = deflate f t \/ TwArm f t.

Definition rt_dcall14 (t : DSt) (din : list Z) (room fl : Z) : Z * DSt * Z * list Z :=
  match deflate14 fl (next_call_rt t din room) with
  | DfRet c t1 => (c, t1, zlen din - zlen (zs_in (d_strm t1)),
                   skipn (length (zs_out (d_strm t))) (zs_out (d_strm t1)))
  | DfUnmodelled => (Z_STREAM_ERROR, t, 0, [])
  end.

Fixpoint rt_dstep14 (fuel : nat) (s : DSt) (din : list Z) (fl room stall : Z)
    : rres (dexit * DSt * list Z) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      match rt_dcall14 s din room fl with
      | (ret, s1, used, made) =>
          rbind (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code) (fun _ =>
          let din1 := skipn (Z.to_nat used) din in
          if ret =? RZ_STREAM_END then ROk (DXEnd, s1, made)
          else if negb (fl =? RZ_FINISH) && is_nil din1 && negb (rlen made =? room) then ROk (DXBreak, s1, made)
          else
            let moved := negb (rlen made =? 0) || negb (used =? 0) in
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then RAb A20_d_stall
            else rbind (rt_dstep14 fuel' s1 din1 fl room stall') (fun '(x, s2, more) => ROk (x, s2, made ++ more)))
      end
  end.

Lemma dstep14_rt : forall IS di de dti dto ii ic ie iti ito cb cc cu fuel s din fl room stall,
  dstep_only (mkZops DSt IS di rt_dcall14 de dti dto ii ic ie iti ito cb cc cu) fuel s din fl room stall
  = rt_dstep14 fuel s din fl room stall.
Proof.
  intros IS di de dti dto ii ic ie iti ito cb cc cu fuel.
  induction fuel as [|n IH]; intros s din fl room stall; [reflexivity|].
  cbn [dstep_only rt_dstep14 d_call].
  destruct (rt_dcall14 s din room fl) as [[[ret s1] used] made].
  destruct (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code);
    cbn [rbind]; try reflexivity.
  rewrite ?IH. reflexivity.
Qed.

Hypothesis Htw : TW.

(** *** The run *)

Section Run.
Variable Inv Inv0 : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis HC : forall s extra c s1, Inv s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  Inv s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1).
Hypothesis HF : forall s, Inv s -> d_status s = FINISH_STATE -> zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0.

Lemma used_rest : forall (k r : list Z), skipn (Z.to_nat (zlen (k ++ r) - zlen r)) (k ++ r) = r.
Proof.
  intros k r. unfold zlen. rewrite length_app.
  replace (Z.to_nat (Z.of_nat (length k + length r) - Z.of_nat (length r))) with (length k) by lia.
  apply skipn_len_app.
Qed.

Theorem twin_run : forall fuel s extra stall x s' o, Inv s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) ->
  exists s'', rt_dstep14 fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s'', o)
    /\ (s'' = s' \/ (x = DXEnd /\ s' = setD_lastflush Z_FINISH (next_call_rt s'' [] R))).
Proof using deflate14 Htw Inv Inv0 fl R HR HC HF.
  induction fuel as [|n IH]; intros s extra stall x s' o Is Hex Hnew E; [discriminate E|].
  cbn [rt_dstep rt_dstep14] in E |- *.
  set (din := zs_in (d_strm s) ++ extra) in *.
  destruct (Htw fl (next_call_rt s din R)) as [Ew | (Ef & t1 & lf & E1 & E2 & Hs & Hb & Hw)].
  - (* the same call *)
    destruct (deflate_ret fl (next_call_rt s din R)) as (c & t1 & Ed).
    destruct (HC s extra c t1 Is Hex Hnew Ed) as (It1 & (k & Ek)).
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
        destruct (IH t1 [] stall' x2 s2 more It1 (Forall_nil _) (fun N => False_ind _ (N eq_refl)) Er)
          as (s3 & E3 & Rel).
        rewrite E3. cbn [rbind]. exists s3. split; [reflexivity | exact Rel].
  - (* the arm *)
    destruct (HC s extra Z_OK t1 Is Hex Hnew E1) as (It1 & (k & Ek)).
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

(** *** D4d's step over the twin, per class invariant *)

Section Cls14.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

(** the twin's step out: an RT step out [s1] with the same exit, and the twin's end state is [s1] or (DXEnd) [s1]
    is the twin's with the room reset and last_flush Z_FINISH *)
Definition StepOut14 (s' : DSt) (x : dexit) : Prop :=
  exists s1, StepOut (InvC J fl) fl s1 x /\ (s' = s1 \/ (x = DXEnd /\ s1 = setD_lastflush Z_FINISH (next_call_rt s' [] R))).

Theorem step_ends14 : mbits fl < 8 * R -> forall s extra, Inv0C J fl s -> Forall (fun b => 0 <= b < 256) extra ->
  zs_in (d_strm s) = [] ->
  exists fuel x s' o, rt_dstep14 fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o) /\ StepOut14 s' x.
Proof using deflate14 Htw J fl R HR Hfl JK JV.
  intros HRm s extra Hi Hex Hin.
  destruct (step_ends J fl R HR Hfl JK JV HRm s extra Hi Hex Hin) as (fuel & x & s1 & o & E & So).
  assert (HC' : forall s extra c s1, InvC J fl s -> Forall (fun b => 0 <= b < 256) extra ->
    (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C J fl s) ->
    deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
    InvC J fl s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1)).
  { intros s0 e0 c0 t0 I0 X0 N0 D0.
    destruct (hc_cls J fl R HR Hfl JK JV s0 e0 c0 t0 I0 X0 N0 D0) as (_ & _ & _ & _ & _ & I1 & _ & _ & K1 & _).
    split; [exact I1 | exact K1]. }
  assert (HF' : forall s, InvC J fl s -> d_status s = FINISH_STATE ->
    zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0).
  { intros s0 (_ & (_ & _ & _ & _ & _ & _ & F & _)) Hs. destruct (F Hs) as (_ & A & B). split; [exact A | exact B]. }
  destruct (twin_run (InvC J fl) (Inv0C J fl) fl R HR HC' HF' fuel s extra 0 x s1 o (proj1 Hi) Hex
              (fun _ => conj Hin Hi) E) as (s'' & E' & Rel).
  exists fuel, x, s'', o. split; [exact E'|]. exists s1. split; [exact So | exact Rel].
Qed.

End Cls14.

(** *** The four classes *)

Theorem sf0_step_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, m2_open_w wbits t fed hdr its slid Ins toks -> RtParamsMl.ml_ok t ->
  GS (d_cfg t) -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] ->
  Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_SF0 wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed hdr its slid Ins toks extra Ho Hm Hg TOk Hin Hex.
  assert (Hi : Inv0C (J_SF0 wbits) fl t).
  { split; [split; [|exact (sf0_lks wbits fl t fed hdr its slid Ins toks Ho Hm Hg TOk)]|].
    - split; [exists fed; split; [exact Hw | right; left; exact (m2_open_of_w _ _ _ _ _ _ _ _ Ho)]|].
      split; [exact Hm | exact Hg].
    - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D. }
  exact (step_ends14 (J_SF0 wbits) fl R HR Hfl (jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) HRm t extra Hi Hex Hin).
Qed.

Theorem l0_step_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_open0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_L0 wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho TOk Hin Hex.
  destruct (l0_lks wbits fl t fed Ho TOk) as (Gs & Lk).
  assert (Hi : Inv0C (J_L0 wbits) fl t).
  { split; [split; [|exact Lk]|].
    - split; [exists fed; split; [exact Hw | right; left; exact Ho] | exact Gs].
    - destruct Ho as (_ & _ & _ & _ & _ & St & _). rewrite St. intros D; discriminate D. }
  exact (step_ends14 (J_L0 wbits) fl R HR Hfl (jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) HRm t extra Hi Hex Hin).
Qed.

Theorem h_step_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, ow HSt Z_HUFFMAN_ONLY wbits t fed hdr its slid Ins toks -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_X HSt Z_HUFFMAN_ONLY wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed hdr its slid Ins toks extra Ho Hg TOk Hin Hex.
  assert (Hi : Inv0C (J_X HSt Z_HUFFMAN_ONLY wbits) fl t).
  { split; [split; [|eapply x_lks; first [exact hst_facts | exact hst_rki | exact Ho | exact Hg | exact TOk]]|].
    - split; [exists fed; split; [exact Hw | right; left; eapply opn_of_w; first [exact hst_facts | exact Ho]]
             | exact Hg].
    - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D. }
  eapply (step_ends14 (J_X HSt Z_HUFFMAN_ONLY wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex | exact Hin
    | (eapply jk_x; first [exact m2_keep_h | exact HR | exact Hfl]) | (eapply jv_x; exact hst_facts)].
Qed.

Theorem r_step_ends14 : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, ow RSt Z_RLE wbits t fed hdr its slid Ins toks -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep14 fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut14 (J_X RSt Z_RLE wbits) fl R s' x.
Proof using deflate14 Htw.
  intros wbits fl R Hw HR Hfl HRm t fed hdr its slid Ins toks extra Ho Hg TOk Hin Hex.
  assert (Hi : Inv0C (J_X RSt Z_RLE wbits) fl t).
  { split; [split; [|eapply x_lks; first [exact rst_facts | exact rst_rki | exact Ho | exact Hg | exact TOk]]|].
    - split; [exists fed; split; [exact Hw | right; left; eapply opn_of_w; first [exact rst_facts | exact Ho]]
             | exact Hg].
    - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D. }
  eapply (step_ends14 (J_X RSt Z_RLE wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex | exact Hin
    | (eapply jk_x; first [exact m2_keep_r | exact HR | exact Hfl]) | (eapply jv_x; exact rst_facts)].
Qed.

End Twin.
