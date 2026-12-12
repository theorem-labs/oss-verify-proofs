(** * ZL2.D4dL0 —        D4d for class L0 (level 0): a harness step from J2's level-0 open state ends; its codes pass
      the harness's check; its stall guard never trips.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The class's invariant [J_L0]: J2's m2_inv0 (any of its states) and D4dDrain2's [GS] (the geometry never changes:
    RtParamsFacts.deflate_cfg).  J2's M2_keep0 (m2_keep0_m) keeps m2_inv0 at every harness call.  [l0_lks] reads the
    light facts off m2_open0; its configuration fact m1_cfg0 gives GS, so the start needs nothing beyond m2_open0. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.SwTally plain_halts.SwInv plain_halts.SwPend plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts Require RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M3.M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2L0Session ubsan_halts.J2M2.M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M2.M2L0Step plain_halts.J2M2.M2L0Mark.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip ubsan_halts.ZL2.D4dCall2 ubsan_halts.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_halts.ZL2.D4dDrain2
  ubsan_halts.ZL2.D4dKeep ubsan_halts.ZL2.D4dHC.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition J_L0 (wbits : Z) (s : DSt) : Prop := (exists fed, m2_inv0 wbits s fed) /\ GS (d_cfg s).

Lemma jk_l0 : forall wbits fl R, 1 <= R -> 0 <= fl <= 5 -> forall s extra c s1, J_L0 wbits s ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J_L0 wbits s1.
Proof.
  intros wbits fl R HR Hfl s extra c s1 ((fed & Hi) & Hg) Hex E.
  split.
  - exists (fed ++ extra).
    assert (Ok : m2_op (RtCall extra R fl)).
    { unfold m2_op, rt_call_ok. split; [exact Hex|]. split; [lia|].
      unfold m2_flush, Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK. lia. }
    exact (proj1 (m2_keep0_m M2L0Mark.m2_l0_marker wbits s fed (RtCall extra R fl) c s1 Hi Ok E)).
  - rewrite (RtParamsFacts.deflate_cfg fl _ c s1 E). exact Hg.
Qed.

Lemma jv_l0 : forall wbits s, J_L0 wbits s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.
Proof.
  intros wbits s ((fed & (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]])) & _) Nd.
  - destruct Hi as ((_ & _ & _ & _ & _ & _ & Hb & _) & _). rewrite Hb. cbn. lia.
  - destruct Ho as (hdr & its & slid & Ins & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & _).
    exact (M2L0Step.wf_range _ Hw).
  - destruct Hc as (hdr & its & fin & b0 & o0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hv & _).
    rewrite Hv. lia.
  - destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & Hv). rewrite Hv. lia.
  - exfalso. exact (Nd Hd).
Qed.

Lemma l0_view_parts : forall t, ls_strstart (d_ls (l0_view t)) = ls_strstart (d_ls t)
  /\ ls_lookahead (d_ls (l0_view t)) = ls_lookahead (d_ls t) /\ ls_windowsize (d_ls (l0_view t)) = ls_windowsize (d_ls t)
  /\ ls_matchavail (d_ls (l0_view t)) = ls_matchavail (d_ls t) /\ d_ts (l0_view t) = d_ts t.
Proof.
  intros t. unfold l0_view, ins_view, park_view, unpark. kvs.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    unfold slide_hash, clear_hash; kvs; repeat split; reflexivity.
Qed.

Lemma l0_lks : forall wbits fl t fed, m2_open0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  GS (d_cfg t) /\ LKs fl t.
Proof.
  intros wbits fl t fed Ho TOk.
  destruct Ho as (hdr & its & slid & Ins & Hh & St & Wr & Ev & Fe & Ch & It & HD & Hp & Hbs & Hla & Fd & Cf & Hw & Sn
                  & Ao & Mt & _).
  destruct HD as [Dc Dw Dwin Dck Dch Dbuf Dfreq Denc Dres Dbb0 Dbble Dma Dma1 Dcand Dpl Dml Dsn].
  destruct Dwin as [Wss Wla Wroom Wws Wslid Wdone Wtot Wb Wib Wwin].
  pose proof (buftoks_extent _ _ _ _ Dbuf) as Bx.
  destruct (l0_view_parts t) as (P1 & P2 & P3 & P4 & P5).
  rewrite P1, P2, P3 in Wroom. rewrite P3 in Wws. rewrite P4 in Dma. rewrite P5 in Bx.
  (* D3 (b) (g-residue): m1_cfg0 at any level-0 geometry: w_size 512..32768, pending_buf_size >= 512 *)
  pose proof (cfg0_ws_rng _ Cf) as Ws. pose proof (cfg0_pbs _ Cf) as Pbr.
  destruct Cf as ((hb & G2) & Lv & Pb & Se & Wb15).
  assert (Gs : GS (d_cfg t)) by (unfold GS; lia).
  pose proof (M2L0Step.wf_range _ Hw) as V.
  split; [exact Gs|].
  split; [unfold rkI; cbn [length Z.of_nat] in Bx; split; [lia|]; split; [lia | lia]|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Gs|].
  split; [intros N; exfalso; exact (N Lv)|].
  split; [intros _; split; [exact V|]; split; [lia | exact Hla]|].
  split; [unfold rkSt; right; right; left; exact St|].
  split; [intros H; rewrite St in H; discriminate H|]. split; [left; exact St|]. split; [exact TOk|].
  assert (Ds : d_strm (l0_view t) = d_strm t)
    by (unfold l0_view, ins_view, park_view; destruct (Z.eqb _ 0); reflexivity).
  rewrite Ds in Wtot. exact Wtot.
Qed.

Theorem l0_step_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_open0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_L0 wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho TOk Hin Hex.
  destruct (l0_lks wbits fl t fed Ho TOk) as (Gs & Lk).
  assert (Hi : Inv0C (J_L0 wbits) fl t).
  { split; [split; [|exact Lk]|].
    - split; [exists fed; split; [exact Hw | right; left; exact Ho] | exact Gs].
    - destruct Ho as (_ & _ & _ & _ & _ & St & _). rewrite St. intros D; discriminate D. }
  exact (step_ends (J_L0 wbits) fl R HR Hfl (jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) HRm t extra Hi Hex Hin).
Qed.
