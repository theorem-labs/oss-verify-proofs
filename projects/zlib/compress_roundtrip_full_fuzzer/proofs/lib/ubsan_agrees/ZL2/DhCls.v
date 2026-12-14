(** * ZL2.DhCls —        DH: one harness step of one class, from the states whole steps reach.

    OWNER: mmap-port (          ; DH's 1.3.1 composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    A section over one class at one window: its states after deflateInit2 ([Init]) and after a break ([Open], J2's
    open state with the bytes fed), its session invariant [Inv] with J2's keep, g-residue's D4d step theorems and
    state invariant [J], and D4c's marker calls (from [Open]; from [Init] the DhInit* files).  [Reach] is the class's
    part of DH's [dh_reach]: Init or Open, no unread input, the output so far, the counters.  [cls_step]: a harness
    step from [Reach] ends; a break lands in [Reach] with the step's bytes, and at a partial / sync / full flush on
    J1's flush point; Z_STREAM_END lands in J2's ended state. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dHC ubsan_agrees.ZL2.D4dInitLoop ubsan_agrees.ZL2.D4dInit ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dCall2
  ubsan_agrees.ZL2.D4dExit ubsan_agrees.ZL2.D4cMark ubsan_agrees.ZL2.D4cCall ubsan_agrees.ZL2.D4cJ1 ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.D4d14Init ubsan_agrees.ZL2.DhTrace.
(* J1FrameE2 (pc-inflate         ;           s4): J1's erratum 2, read by glue r7's DH_STEP *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.J1FrameE2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma dh_m2_flush : forall fl, 0 <= fl <= 5 -> m2_flush fl.
Proof.
  intros fl H. unfold m2_flush, Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK. lia.
Qed.

Lemma dh_mark_nf : forall fl, is_mark fl -> fl <> Z_FINISH.
Proof. intros fl [-> | [-> | ->]]; discriminate. Qed.

(** a state with the class invariant [InvC] is BUSY or FINISH, and FINISH only at Z_FINISH *)
Lemma invc_busy : forall J fl s, InvC J fl s -> fl <> Z_FINISH -> d_status s = BUSY_STATE.
Proof.
  intros J fl s (_ & (_ & _ & _ & _ & _ & _ & F & B & _)) Hf.
  destruct B as [B|B]; [exact B|]. exfalso. exact (Hf (proj1 (F B))).
Qed.

Definition FPt (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t)) (length (zs_out (d_strm t))) fed.

Section Cls.
Variable wbits : Z.
Variable J : DSt -> Prop.
Variable Aux : DSt -> Prop.
Variable Init Open Inv : DSt -> list Z -> Prop.

Hypothesis HJK : forall fl R, 1 <= R -> 0 <= fl <= 5 -> forall s extra c s1, J s ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis HJV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.
Hypothesis HJAux : forall s, J s -> Aux s.

Hypothesis Hkeep : forall t fed extra ao fl c t1, Inv t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  m2_flush fl -> deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  Inv t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Hypothesis HinitInv : forall t fed, Init t fed -> Inv t fed.
Hypothesis HopenInv : forall t fed, Open t fed -> Inv t fed.
Hypothesis HinvBusy : forall t fed, Inv t fed -> d_status t = BUSY_STATE -> Open t fed.
Hypothesis HopenFed : forall t fed, Open t fed -> zs_done (d_strm t) ++ zs_in (d_strm t) = fed.

(** D4d's facts: the step ends from either state, and the class invariant holds there *)
Hypothesis HinitI : forall t fed, Init t fed -> Aux t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> InvI J t.
Hypothesis HopenI : forall fl t fed, Open t fed -> Aux t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Inv0C J fl t.
Hypothesis HinitEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, Init t fed -> Aux t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC J fl) fl s' x.
Hypothesis HopenEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, Open t fed -> Aux t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC J fl) fl s' x.

(** D4c's marker calls, from the open state and (DhInit* ) from deflateInit2's state *)
Hypothesis HmOpen : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> Open t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> Open t1 (fed ++ extra).
Hypothesis HmFull : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> Open t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) = 0 ->
  d_lastflush t1 = -1.
Hypothesis HmBreak : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> Open t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK fl) ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  FPt wbits t1 (fed ++ extra).
Hypothesis HinitMark : forall t fed extra ao f c t1, Init t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  is_mark f -> extra <> [] ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  (zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1) /\ (zs_availout (d_strm t1) <> 0 -> FPt wbits t1 (fed ++ extra)).

Definition Reach (t : DSt) (fed out : list Z) : Prop :=
  (Init t fed \/ Open t fed) /\ Aux t /\ zs_in (d_strm t) = [] /\ zs_out (d_strm t) = out
  /\ zs_totalout (d_strm t) = zlen out /\ zs_totalin (d_strm t) = zlen fed.

Definition ClsOut (s' : DSt) (fed out : list Z) (x : dexit) : Prop :=
  (x = DXBreak -> Reach s' fed out)
  /\ (x = DXEnd -> m1_ended wbits s' fed /\ zs_out (d_strm s') = out
                  /\ zs_totalin (d_strm s') = zlen fed /\ zs_totalout (d_strm s') = zlen out).

(** the end of a step, from the trace and D4d's StepOut *)
Lemma cls_finish : forall fl t s' x o fed out,
  StepOut (InvC J fl) fl s' x -> TraceOut Inv (m1_ended wbits) t s' fed x o -> zs_out (d_strm t) = out ->
  ClsOut s' fed (out ++ o) x.
Proof.
  intros fl t s' x o fed out SO (Hi' & Ho' & He') Hout.
  pose proof (step_cnt J fl s' x SO) as (To' & Ti').
  split.
  - intros ->. pose proof (brk_busy J fl s' SO) as Bu.
    destruct SO as ((Js & _) & Hb & _). destruct (Hb eq_refl) as (I0 & _ & _).
    pose proof (HinvBusy _ _ Hi' Bu) as Ho.
    split; [right; exact Ho|]. split; [exact (HJAux _ Js)|]. split; [exact I0|].
    split; [rewrite Ho', Hout; reflexivity|].
    split; [rewrite To', Ho', Hout; reflexivity|].
    rewrite Ti'. pose proof (HopenFed _ _ Ho) as F. rewrite I0, app_nil_r in F. rewrite F. reflexivity.
  - intros ->. pose proof (He' eq_refl) as Hen. split; [exact Hen|].
    split; [rewrite Ho', Hout; reflexivity|].
    split.
    + rewrite Ti'. destruct Hen as ((_ & _ & _ & _ & _ & _ & _ & Hdn & _) & _). rewrite Hdn. reflexivity.
    + rewrite To', Ho', Hout. reflexivity.
Qed.

Theorem cls_step : forall p R fl t fed out, Reach t fed out -> Forall (fun b => 0 <= b < 256) p ->
  1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R -> (fl <> Z_FINISH -> p <> []) ->
  exists fuel x s' o, rt_dstep fuel t p fl R 0 = ROk (x, s', o) /\ ClsOut s' (fed ++ p) (out ++ o) x
    /\ (x = DXBreak -> is_mark fl -> FPt wbits s' (fed ++ p)).
Proof using wbits J Aux Init Open Inv HJK HJV HJAux Hkeep HinitInv HopenInv HinvBusy HopenFed HinitI HopenI HinitEnds HopenEnds HmOpen HmFull HmBreak HinitMark.
  intros p R fl t fed out (Hio & Ha & Hin & Hout & To & Ti) Hp HR Hfl Hm8 Hpc.
  pose proof (HJK fl R HR Hfl) as JK.
  assert (Hkeep' : forall t0 fed0 extra c t1, Inv t0 fed0 -> Forall (fun b => 0 <= b < 256) extra ->
            deflate fl (next_call_rt t0 (zs_in (d_strm t0) ++ extra) R) = DfRet c t1 ->
            Inv t1 (fed0 ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed0 ++ extra)))
    by (intros t0 fed0 extra c t1 Hi Hex Hd; exact (Hkeep t0 fed0 extra R fl c t1 Hi Hex ltac:(lia) (dh_m2_flush fl Hfl) Hd)).
  assert (TOk : zs_totalout (d_strm t) = zlen (zs_out (d_strm t))) by (rewrite To, Hout; reflexivity).
  assert (Ep : zs_in (d_strm t) ++ p = p) by (rewrite Hin; reflexivity).
  assert (HmO : forall t0 fed0 extra c t1, is_mark fl -> Open t0 fed0 -> Forall (fun b => 0 <= b < 256) extra ->
            deflate fl (next_call_rt t0 (zs_in (d_strm t0) ++ extra) R) = DfRet c t1 -> Open t1 (fed0 ++ extra))
    by (intros t0 fed0 extra c t1 Hmk; apply (HmOpen fl R t0 fed0 extra c t1 Hmk ltac:(lia))).
  assert (HmF : forall t0 fed0 extra c t1, is_mark fl -> Open t0 fed0 -> Forall (fun b => 0 <= b < 256) extra ->
            deflate fl (next_call_rt t0 (zs_in (d_strm t0) ++ extra) R) = DfRet c t1 ->
            zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1)
    by (intros t0 fed0 extra c t1 Hmk; apply (HmFull fl R t0 fed0 extra c t1 Hmk ltac:(lia))).
  assert (HmB : forall t0 fed0 extra c t1, is_mark fl -> Open t0 fed0 -> Forall (fun b => 0 <= b < 256) extra ->
            (zs_in (d_strm t0) ++ extra <> [] \/ RANK (d_lastflush t0) < RANK fl) ->
            deflate fl (next_call_rt t0 (zs_in (d_strm t0) ++ extra) R) = DfRet c t1 ->
            zs_availout (d_strm t1) <> 0 -> FPt wbits t1 (fed0 ++ extra))
    by (intros t0 fed0 extra c t1 Hmk; apply (HmBreak fl R t0 fed0 extra c t1 Hmk ltac:(lia))).
  destruct Hio as [HI | HO].
  - (* from deflateInit2's state *)
    assert (Hpc' : p <> [] \/ fl = Z_FINISH)
      by (destruct (Z.eq_dec fl Z_FINISH) as [E|E]; [right; exact E | left; exact (Hpc E)]).
    destruct (HinitEnds fl R HR Hfl Hm8 t fed p HI Ha TOk Hin Hp Hpc') as (fuel & x & s' & o & E & SO).
    pose proof (HinitI t fed HI Ha TOk) as HII.
    pose proof (trace_init J fl R HR Hfl JK HJV Inv (m1_ended wbits) Hkeep' fuel t p 0 x s' o fed E HII
                  (HinitInv _ _ HI) Hp Hin Hpc') as TR.
    exists fuel, x, s', o.
    split; [rewrite <- Ep; exact E|]. split; [exact (cls_finish fl t s' x o (fed ++ p) out SO TR Hout)|].
    intros -> Hmk.
    pose proof (dh_mark_nf fl Hmk) as Hnf.
    assert (Hpne : p <> []) by exact (Hpc Hnf).
    destruct fuel as [|n]; [discriminate E|].
    destruct (deflate_ret fl (next_call_rt t (zs_in (d_strm t) ++ p) R)) as (c & s1 & Ed).
    pose proof (hc_init J fl R HR Hfl JK HJV t p c s1 HII Hp Hin (or_introl Hpne) Ed) as CF.
    destruct (HinitMark t fed p R fl c s1 HI Hp ltac:(lia) Hmk Hpne Ed) as (Hfu & Hbr).
    pose proof (proj1 (Hkeep' t fed p c s1 (HinitInv _ _ HI) Hp Ed)) as Hi1.
    pose proof CF as (_ & _ & _ & _ & _ & Is1 & _).
    pose proof (HinvBusy _ _ Hi1 (invc_busy J fl s1 Is1 Hnf)) as Hm1.
    refine (mark_rest J fl R Open (FPt wbits) Hnf (rank_neg1 fl Hmk) n t p c s1 0 s' o fed _ CF Ed Hm1 Hfu Hbr E).
    intros s1' stall' s'' o' fed' Er Is1' Hm1' Hnd1.
    rewrite <- (app_nil_r fed').
    apply (trace_mark J fl R HR Hfl JK HJV Open (FPt wbits) Hnf (rank_neg1 fl Hmk)
             (fun t0 fed0 extra c0 t1 => HmO t0 fed0 extra c0 t1 Hmk)
             (fun t0 fed0 extra c0 t1 => HmF t0 fed0 extra c0 t1 Hmk)
             (fun t0 fed0 extra c0 t1 => HmB t0 fed0 extra c0 t1 Hmk) n s1' [] stall' s'' o' fed');
      [rewrite app_nil_r; exact Er | exact Is1' | exact Hm1' | constructor | |].
    + intros N; exfalso; exact (N eq_refl).
    + rewrite app_nil_r. exact Hnd1.
  - (* from a break *)
    destruct (HopenEnds fl R HR Hfl Hm8 t fed p HO Ha TOk Hin Hp) as (fuel & x & s' & o & E & SO).
    pose proof (HopenI fl t fed HO Ha TOk Hin) as HI0.
    pose proof (trace J fl R HR Hfl JK HJV Inv (m1_ended wbits) Hkeep' fuel t p 0 x s' o fed E (proj1 HI0)
                  (HopenInv _ _ HO) Hp (fun _ => conj Hin HI0)) as TR.
    exists fuel, x, s', o.
    split; [rewrite <- Ep; exact E|]. split; [exact (cls_finish fl t s' x o (fed ++ p) out SO TR Hout)|].
    intros -> Hmk.
    pose proof (dh_mark_nf fl Hmk) as Hnf.
    assert (Hpne : p <> []) by exact (Hpc Hnf).
    exact (trace_mark J fl R HR Hfl JK HJV Open (FPt wbits) Hnf (rank_neg1 fl Hmk)
             (fun t0 fed0 extra c0 t1 => HmO t0 fed0 extra c0 t1 Hmk)
             (fun t0 fed0 extra c0 t1 => HmF t0 fed0 extra c0 t1 Hmk)
             (fun t0 fed0 extra c0 t1 => HmB t0 fed0 extra c0 t1 Hmk) fuel t p 0 s' o fed E (proj1 HI0) HO Hp
             (fun _ => conj Hin HI0) (or_introl (fun N => Hpne (eq_trans (eq_sym Ep) N)))).
Qed.

(** ** The same step over zlib 1.4's twin of RT's deflate (g-residue's D4d14): the same exit and bytes; the end
    state is RT's, or RT's with the room reset and last_flush Z_FINISH, so it carries the same frame *)

Definition ClsOut14 (s' : DSt) (fed out : list Z) (x : dexit) : Prop :=
  (x = DXBreak -> Reach s' fed out)
  /\ (x = DXEnd -> exists s1, m1_ended wbits s1 fed /\ zs_out (d_strm s1) = out /\ zs_out (d_strm s') = out
        /\ d_status s' = d_status s1 /\ zs_totalin (d_strm s') = zlen fed /\ zs_totalout (d_strm s') = zlen out).

Theorem cls_step14 : forall deflate14, TW deflate14 ->
  forall p R fl t fed out, Reach t fed out -> Forall (fun b => 0 <= b < 256) p ->
  1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R -> (fl <> Z_FINISH -> p <> []) ->
  exists fuel x s'' o, rt_dstep14 deflate14 fuel t p fl R 0 = ROk (x, s'', o)
    /\ ClsOut14 s'' (fed ++ p) (out ++ o) x
    /\ (x = DXBreak -> is_mark fl -> FPt wbits s'' (fed ++ p)).
Proof using wbits J Aux Init Open Inv HJK HJV HJAux Hkeep HinitInv HopenInv HinvBusy HopenFed HinitI HopenI HinitEnds HopenEnds HmOpen HmFull HmBreak HinitMark.
  intros deflate14 Htw p R fl t fed out Hr Hp HR Hfl Hm8 Hpc.
  pose proof Hr as (Hio & Ha & Hin & Hout & To & Ti).
  destruct (cls_step p R fl t fed out Hr Hp HR Hfl Hm8 Hpc) as (fuel & x & s' & o & E & (Cb & Ce) & Fm).
  pose proof (HJK fl R HR Hfl) as JK.
  assert (TOk : zs_totalout (d_strm t) = zlen (zs_out (d_strm t))) by (rewrite To, Hout; reflexivity).
  assert (Ep : zs_in (d_strm t) ++ p = p) by (rewrite Hin; reflexivity).
  assert (HC' : forall s extra c s1, InvC J fl s -> Forall (fun b => 0 <= b < 256) extra ->
    (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C J fl s) ->
    deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
    InvC J fl s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1)).
  { intros s0 e0 c0 t0 I0 X0 N0 D0.
    destruct (hc_cls J fl R HR Hfl JK HJV s0 e0 c0 t0 I0 X0 N0 D0) as (_ & _ & _ & _ & _ & I1 & _ & _ & K1 & _).
    split; [exact I1 | exact K1]. }
  assert (HCS' : forall s extra c s1, InvI J s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
    (extra <> [] \/ fl = Z_FINISH) ->
    deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
    InvC J fl s1 /\ exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1)).
  { intros s0 e0 c0 t0 I0 X0 N0 P0 D0.
    destruct (hc_init J fl R HR Hfl JK HJV s0 e0 c0 t0 I0 X0 N0 P0 D0) as (_ & _ & _ & _ & _ & I1 & _ & _ & K1 & _).
    split; [exact I1 | exact K1]. }
  assert (HF' : forall s, InvC J fl s -> d_status s = FINISH_STATE ->
    zs_in (d_strm s) = [] /\ ls_lookahead (d_ls s) = 0).
  { intros s0 (_ & (_ & _ & _ & _ & _ & _ & F & _)) Hs. destruct (F Hs) as (_ & A & B). split; [exact A | exact B]. }
  rewrite <- Ep in E.
  assert (Tw : exists s'', rt_dstep14 deflate14 fuel t (zs_in (d_strm t) ++ p) fl R 0 = ROk (x, s'', o)
            /\ (s'' = s' \/ (x = DXEnd /\ s' = setD_lastflush Z_FINISH (next_call_rt s'' [] R)))).
  { destruct Hio as [HI | HO].
    - assert (Hpc' : p <> [] \/ fl = Z_FINISH)
        by (destruct (Z.eq_dec fl Z_FINISH) as [Ef|Ef]; [right; exact Ef | left; exact (Hpc Ef)]).
      exact (twin_init deflate14 Htw (InvC J fl) (Inv0C J fl) (InvI J) fl R HR HC' HCS' HF' fuel t p x s' o
               (HinitI t fed HI Ha TOk) Hp Hin Hpc' E).
    - pose proof (HopenI fl t fed HO Ha TOk Hin) as HI0.
      exact (twin_run deflate14 Htw (InvC J fl) (Inv0C J fl) fl R HR HC' HF' fuel t p 0 x s' o (proj1 HI0) Hp
               (fun _ => conj Hin HI0) E). }
  destruct Tw as (s'' & E'' & Rel).
  exists fuel, x, s'', o. split; [rewrite <- Ep; exact E''|].
  split; [split|].
  - intros Ex. destruct Rel as [-> | (D & _)]; [exact (Cb Ex) | rewrite Ex in D; discriminate D].
  - intros Ex. destruct (Ce Ex) as (Hen & Eo & Ti' & To').
    exists s'. split; [exact Hen|]. split; [exact Eo|].
    destruct Rel as [-> | (_ & Es)].
    + split; [exact Eo|]. split; [reflexivity|]. split; [exact Ti' | exact To'].
    + destruct (end_same s'' R) as (Ein & Eto & Eout & _ & _ & _ & Est & _). rewrite <- Es in Ein, Eto, Eout, Est.
      split; [rewrite <- Eout; exact Eo|]. split; [symmetry; exact Est|].
      split; [rewrite <- Ein; exact Ti' | rewrite <- Eto; exact To'].
  - intros Ex Hmk. destruct Rel as [-> | (D & _)]; [exact (Fm Ex Hmk) | rewrite Ex in D; discriminate D].
Qed.

End Cls.
