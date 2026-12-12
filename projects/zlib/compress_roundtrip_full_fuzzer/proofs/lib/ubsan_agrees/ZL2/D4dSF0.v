(** * ZL2.D4dSF0 —        D4d for class SF0 (levels 1-9, default / filtered / fixed strategy): a harness step from
      J2's open state ends; its codes pass the harness's check; its stall guard never trips.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The class's invariant [J_SF0]: J2's m2_inv (any of its states), RtParamsMl's ml_ok (matchlen at most lookahead +
    1 once it reaches MIN_MATCH; true at deflateInit, kept by every call: RtParamsMl.deflate_ml), and D4dDrain2's
    [GS] on the geometry (w_size <= 32768, pending_buf_size >= 8; the geometry never changes:
    RtParamsFacts.deflate_cfg).  J2's M2_keep (m2_keep_ok) keeps m2_inv at every harness call.  [sf0_lks] reads the
    light facts off the open state m2_open_w (dh_reach's content). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.SwTally plain_halts.SwInv plain_halts.SwPend plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsFacts ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open ubsan_agrees.J2M2.M2Frame ubsan_agrees.J2M2.M2Done.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2L0Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2
  ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dHC.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition J_SF0 (wbits : Z) (s : DSt) : Prop :=
  (exists fed, m2_inv wbits s fed) /\ RtParamsMl.ml_ok s /\ GS (d_cfg s).

Lemma jk_sf0 : forall wbits fl R, 1 <= R -> 0 <= fl <= 5 -> forall s extra c s1, J_SF0 wbits s ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J_SF0 wbits s1.
Proof.
  intros wbits fl R HR Hfl s extra c s1 ((fed & Hi) & Hm & Hg) Hex E.
  split; [|split].
  - exists (fed ++ extra).
    assert (Ok : m2_op (RtCall extra R fl)).
    { unfold m2_op, rt_call_ok. split; [exact Hex|]. split; [lia|].
      unfold m2_flush, Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK. lia. }
    exact (proj1 (m2_keep_ok wbits s fed (RtCall extra R fl) c s1 Hi Ok E)).
  - exact (RtParamsMl.deflate_ml fl _ c s1 E Hm).
  - rewrite (RtParamsFacts.deflate_cfg fl _ c s1 E). exact Hg.
Qed.

Lemma jv_sf0 : forall wbits s, J_SF0 wbits s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.
Proof.
  intros wbits s ((fed & (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]])) & _ & _) Nd.
  - destruct Hi as (_ & _ & _ & _ & _ & _ & Hb & _). rewrite Hb. cbn. lia.
  - exact (M2L0Step.wf_range _ (m2_open_wf wbits s fed Ho)).
  - destruct Hc as (hdr & its & evf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hv & _). rewrite Hv. lia.
  - destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & Hv). rewrite Hv. lia.
  - exfalso. exact (Nd Hd).
Qed.

Lemma sf0_lks : forall wbits fl t fed hdr its slid Ins toks, m2_open_w wbits t fed hdr its slid Ins toks ->
  RtParamsMl.ml_ok t -> GS (d_cfg t) -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> LKs fl t.
Proof.
  intros wbits fl t fed hdr its slid Ins toks Ho Hm Hg TOk.
  destruct Ho as (Hh & St & Wr & Ev & Fe & Ch & It & (HD & Hp) & Fd & Cf & Sd & Ao & Io).
  destruct HD as [Dc Dw Dwin Dck Dch Dbuf Dfreq Denc Dres Dbb0 Dbble Dma Dma1 Dcand Dpl Dml Dsn].
  destruct Dwin as [Wss Wla Wroom Wws Wslid Wdone Wtot Wb Wib Wwin].
  pose proof (buftoks_extent _ _ _ _ Dbuf) as Bx.
  destruct Cf as (G2 & Lv & Sg & Se).
  cbn [ins_view d_ls d_ts d_strm d_cfg setD_ls ls_strstart ls_lookahead ls_windowsize ls_blockstart ls_matchavail
       ls_matchlen setL_insert] in Wss, Wla, Wroom, Wws, Bx, Dbble, Dma.
  split; [unfold rkI; split; [lia|]; split; [lia | lia]|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Hg|].
  split.
  { intros _. split.
    - unfold MLs, RtParamsMl.ml_ok, RtParamsMl.MLl in *. change MIN_MATCH with 3 in *. lia.
    - intros Hf. destruct Sd as (_ & Sf & _) (* D1b (mmap-port): m1_side's third part, D2's window clause *). destruct (Sf Hf) as (_ & (_ & _ & Dm) & _).
      cbn [ins_view d_ls setD_ls ls_matchlen setL_insert] in Dm. unfold MLf. right. exact Dm. }
  split; [intros L0; lia|].
  split; [unfold rkSt; right; right; left; exact St|].
  split; [intros H; rewrite St in H; discriminate H|]. split; [left; exact St|]. split; [exact TOk | exact Wtot].
Qed.

Theorem sf0_step_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, m2_open_w wbits t fed hdr its slid Ins toks -> RtParamsMl.ml_ok t ->
  GS (d_cfg t) -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] ->
  Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_SF0 wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed hdr its slid Ins toks extra Ho Hm Hg TOk Hin Hex.
  assert (Hi : Inv0C (J_SF0 wbits) fl t).
  { split; [split; [|exact (sf0_lks wbits fl t fed hdr its slid Ins toks Ho Hm Hg TOk)]|].
    - split; [exists fed; split; [exact Hw | right; left; exact (m2_open_of_w _ _ _ _ _ _ _ _ Ho)]|].
      split; [exact Hm | exact Hg].
    - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D. }
  exact (step_ends (J_SF0 wbits) fl R HR Hfl (jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) HRm t extra Hi Hex Hin).
Qed.
