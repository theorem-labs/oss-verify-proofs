(** * ZL2.D4dHR —        D4d for classes H and R (Huffman-only, RLE): a harness step from J2's open state ends; its
      codes pass the harness's check; its stall guard never trips.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Section [Kit], over J2's kit (CSt, X) with its facts lemma (hst_facts / rst_facts), its keep (m2_keep_h /
    m2_keep_r) and the walk's rkI facts: the invariant [J_X] is m2_inv_x plus [GS]; the open state is m2_open_x. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.DfArm plain_halts.RtSession plain_halts.DhPre plain_halts.DrFill plain_halts.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2KitHR ubsan_agrees.J2M2.M2KitHRK ubsan_agrees.J2M2.M2FaceHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2L0Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2
  ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dHC.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Kit.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Hypothesis Hfacts : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Hypothesis Hkeep : M2_keep_x CSt X.
Hypothesis Hrk : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s -> rkI s.

Definition J_X (wbits : Z) (s : DSt) : Prop := (exists fed, m2_inv_x CSt X wbits s fed) /\ GS (d_cfg s).

Lemma jk_x : forall wbits fl R, 1 <= R -> 0 <= fl <= 5 -> forall s extra c s1, J_X wbits s ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J_X wbits s1.
Proof using CSt X Hkeep.
  intros wbits fl R HR Hfl s extra c s1 ((fed & Hi) & Hg) Hex E.
  split.
  - exists (fed ++ extra).
    assert (Ok : m2_op (RtCall extra R fl)).
    { unfold m2_op, rt_call_ok. split; [exact Hex|]. split; [lia|].
      unfold m2_flush, Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK. lia. }
    exact (proj1 (Hkeep wbits s fed (RtCall extra R fl) c s1 Hi Ok E)).
  - rewrite (RtParamsFacts.deflate_cfg fl _ c s1 E). exact Hg.
Qed.

Lemma jv_x : forall wbits s, J_X wbits s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.
Proof using CSt X Hfacts.
  intros wbits s ((fed & (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]])) & _) Nd.
  - destruct Hi as (_ & _ & _ & _ & _ & _ & Hb & _). rewrite Hb. cbn. lia.
  - destruct Ho as (hdr & its & slid & Ins & toks & Hw).
    exact (M2L0Step.wf_range _ (ow_wf CSt X Hfacts wbits s fed hdr its slid Ins toks Hw)).
  - destruct Hc as (hdr & its & evf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hv & _). rewrite Hv. lia.
  - destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & Hv). rewrite Hv. lia.
  - exfalso. exact (Nd Hd).
Qed.

Lemma x_lks : forall wbits fl t fed hdr its slid Ins toks, ow CSt X wbits t fed hdr its slid Ins toks ->
  GS (d_cfg t) -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> LKs fl t.
Proof using CSt X Hfacts Hrk.
  intros wbits fl t fed hdr its slid Ins toks Ho Hg TOk.
  destruct Ho as (Hh & St & Wr & Ev & Fe & Ch & It & HC & Fd & Cf & Sn).
  pose proof (Hrk _ _ _ _ _ _ HC) as Ik.
  destruct (Hfacts _ _ _ _ _ _ HC) as (Dc & _ & Wi & (Ma & Pl & Ml) & _ & _).
  destruct Wi as [Wss Wla Wroom Wws Wslid Wdone Wtot Wb Wib Wwin].
  destruct Cf as (G2 & Lv & Sg & Se).
  split; [exact Ik|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Hg|].
  split; [intros _; unfold MLc, MLs, MLf; split; [right; exact Ml | intros _; right; exact Ml]|].
  split; [intros L0; lia|].
  split; [unfold rkSt; right; right; left; exact St|].
  split; [intros H; rewrite St in H; discriminate H|]. split; [left; exact St|]. split; [exact TOk | exact Wtot].
Qed.

Theorem x_step_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, ow CSt X wbits t fed hdr its slid Ins toks -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X wbits) fl) fl s' x.
Proof using CSt X Hfacts Hkeep Hrk.
  intros wbits fl R Hw HR Hfl HRm t fed hdr its slid Ins toks extra Ho Hg TOk Hin Hex.
  assert (Hi : Inv0C (J_X wbits) fl t).
  { split; [split; [|exact (x_lks wbits fl t fed hdr its slid Ins toks Ho Hg TOk)]|].
    - split; [exists fed; split; [exact Hw | right; left; exact (opn_of_w CSt X wbits t fed hdr its slid Ins toks Ho)]
             | exact Hg].
    - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D. }
  exact (step_ends (J_X wbits) fl R HR Hfl (jk_x wbits fl R HR Hfl) (jv_x wbits) HRm t extra Hi Hex Hin).
Qed.

End Kit.

(** ** The walk's rkI facts, per kit *)

Lemma dsinv_rki : forall g wrap slid Ins toks s, DsInv g wrap slid Ins toks s -> rkI s.
Proof.
  intros g wrap slid Ins toks s HD.
  pose proof (buftoks_extent _ _ _ _ (di_buf _ _ _ _ _ _ HD)) as Bx.
  pose proof (di_bble _ _ _ _ _ _ HD) as Bl. pose proof (di_ma _ _ _ _ _ _ HD) as Ma.
  unfold rkI. split; [lia|]. split; [lia | lia].
Qed.

Lemma hst_rki : forall g wrap slid Ins toks s, HSt g wrap slid Ins toks s -> rkI s.
Proof.
  intros g wrap slid Ins toks s ((( h & HD) & _) & _).
  pose proof (dsinv_rki _ _ _ _ _ _ HD) as R. unfold rkI in *. unfold ins_view in R. kvsh R. exact R.
Qed.

Lemma rst_rki : forall g wrap slid Ins toks s, RSt g wrap slid Ins toks s -> rkI s.
Proof.
  intros g wrap slid Ins toks s ((( h & m & HD) & _) & _).
  pose proof (dsinv_rki _ _ _ _ _ _ HD) as R. unfold rkI in *. unfold ins_view, rset in R. kvsh R. exact R.
Qed.

Theorem h_step_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, ow HSt Z_HUFFMAN_ONLY wbits t fed hdr its slid Ins toks -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X HSt Z_HUFFMAN_ONLY wbits) fl) fl s' x.
Proof. exact (x_step_ends HSt Z_HUFFMAN_ONLY hst_facts m2_keep_h hst_rki). Qed.

Theorem r_step_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed hdr its slid Ins toks extra, ow RSt Z_RLE wbits t fed hdr its slid Ins toks -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X RSt Z_RLE wbits) fl) fl s' x.
Proof. exact (x_step_ends RSt Z_RLE rst_facts m2_keep_r rst_rki). Qed.
