(** * ZL2.D4dInitCls —        D4d: the four classes' first harness step, from deflateInit2's state.

    OWNER: g-residue (          ; mmap-port        ask). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    For each class, D4dInit's [LKsI] read off J2's init state (m1_init for SF0, m2_init0 for L0, m1_init_k for the
    H / R kits), and [init_step_ends] at the class's invariant:
    - [sf0_init_ends]: from m1_init, with ml_ok, GS and total_out = |out| (the composition's start facts);
    - [l0_init_ends]: from m2_init0 with total_out = |out| (GS from m1_cfg0, as in D4dL0);
    - [h_init_ends] / [r_init_ends]: from m1_init_k at HSt / RSt's strategy, with GS and total_out = |out|.
    Each takes the harness's piece condition [extra <> [] \/ fl = Z_FINISH] (harness_dstep) and ends with D4dHC's
    StepOut, as D4dSF0 / D4dL0 / D4dHR's open-state theorems do. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank ubsan_agrees.ZL2.D4dCall2 ubsan_agrees.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dKeep
  ubsan_agrees.ZL2.D4dHC ubsan_agrees.ZL2.D4dSF0 ubsan_agrees.ZL2.D4dL0 ubsan_agrees.ZL2.D4dHR ubsan_agrees.ZL2.D4dInit.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. SF0 *)

Lemma sf0_lksI : forall wbits t fed, m1_init wbits t fed -> RtParamsMl.ml_ok t -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> LKsI t.
Proof.
  intros wbits t fed Hi Hm Hg TOk.
  destruct Hi as (St & Wr & Ef & Ei & Ed & Eo & Eb & HD & Cf & Wbt & Sd).
  destruct HD as [Dc Dw Dwin Dck Dch Dbuf Dfreq Denc Dres Dbb0 Dbble Dma Dma1 Dcand Dpl Dml Dsn].
  destruct Dwin as [Wss Wla Wroom Wws Wslid Wdone Wtot Wb Wib Wwin].
  pose proof (buftoks_extent _ _ _ _ Dbuf) as Bx.
  destruct Cf as (G2 & Lv & Sg & Se).
  split; [unfold rkI; cbn [length Z.of_nat] in Bx; split; [lia|]; split; [lia | lia]|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Hg|].
  split.
  { intros _. split.
    - unfold MLs, RtParamsMl.ml_ok, RtParamsMl.MLl in *. change MIN_MATCH with 3 in *. lia.
    - intros Hf. destruct Sd as (_ & Sf & _) (* D1b (mmap-port): m1_side's third part, D2's window clause *). destruct (Sf Hf) as (_ & (_ & _ & Dm) & _). unfold MLf. right. exact Dm. }
  split; [intros L0; lia|].
  split; [destruct (15 <? wbits); [right | left]; exact St|].
  split; [rewrite Eb; reflexivity|].
  split; [exact TOk | exact Wtot].
Qed.

Theorem sf0_init_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init wbits t fed -> RtParamsMl.ml_ok t -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_SF0 wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hm Hg TOk Hex Hpc.
  assert (Hi : InvI (J_SF0 wbits) t).
  { split; [|exact (sf0_lksI wbits t fed Ho Hm Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho]|]. split; [exact Hm | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  exact (init_step_ends (J_SF0 wbits) fl R HR Hfl (jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) HRm t extra Hi Hex Hin
           Hpc).
Qed.

(** ** 2. L0 *)

Lemma l0_lksI : forall wbits t fed, m2_init0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  GS (d_cfg t) /\ LKsI t.
Proof.
  intros wbits t fed (Hi & HD & Hp & Sn & Mt) TOk.
  destruct Hi as (St & Wr & Ef & Ei & Ed & Eo & Eb & Wi & Bs0 & La0 & Ck & Cf & Wbt).
  destruct Wi as [Wss Wla Wroom Wws Wslid Wdone Wtot Wbb Wib Wwin].
  destruct HD as [Dc Dw Dwin Dck Dch Dbuf Dfreq Denc Dres Dbb0 Dbble Dma Dma1 Dcand Dpl Dml Dsn].
  pose proof (buftoks_extent _ _ _ _ Dbuf) as Bx.
  destruct (l0_view_parts t) as (P1 & P2 & P3 & P4 & P5). rewrite P4 in Dma. rewrite P5 in Bx.
  (* D3 (b) (g-residue): m1_cfg0 at any level-0 geometry: w_size 512..32768, pending_buf_size >= 512 *)
  pose proof (cfg0_ws_rng _ Cf) as Ws. pose proof (cfg0_pbs _ Cf) as Pbr.
  destruct Cf as ((hb & G2) & Lv & Pb & Se & Wb15).
  assert (Gs : GS (d_cfg t)) by (unfold GS; lia).
  split; [exact Gs|].
  split; [unfold rkI; cbn [length Z.of_nat] in Bx; split; [lia|]; split; [lia | lia]|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Gs|].
  split; [intros N; exfalso; exact (N Lv)|].
  split; [intros _; rewrite Eb; cbn [bw_valid]; split; [lia|]; split; [lia | exact La0]|].
  split; [destruct (15 <? wbits); [right | left]; exact St|].
  split; [rewrite Eb; reflexivity|].
  split; [exact TOk | exact Wtot].
Qed.

Theorem l0_init_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_init0 wbits t fed -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  Forall (fun b => 0 <= b < 256) extra -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_L0 wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho TOk Hex Hpc.
  destruct (l0_lksI wbits t fed Ho TOk) as (Gs & Lk).
  assert (Hi : InvI (J_L0 wbits) t).
  { split; [|exact Lk]. split; [exists fed; split; [exact Hw | left; exact Ho] | exact Gs]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as ((_ & _ & _ & Ei & _) & _); exact Ei).
  exact (init_step_ends (J_L0 wbits) fl R HR Hfl (jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) HRm t extra Hi Hex Hin Hpc).
Qed.

(** ** 3. The H / R kits *)

Lemma x_lksI : forall X wbits t fed, m1_init_k X wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> LKsI t.
Proof.
  intros X wbits t fed Hi Hg TOk.
  destruct Hi as (St & Wr & Ef & Ei & Ed & Eo & Eb & HD & Cf & Wbt & Sd).
  destruct HD as [Dc Dw Dwin Dck Dch Dbuf Dfreq Denc Dres Dbb0 Dbble Dma Dma1 Dcand Dpl Dml Dsn].
  destruct Dwin as [Wss Wla Wroom Wws Wslid Wdone Wtot Wb Wib Wwin].
  pose proof (buftoks_extent _ _ _ _ Dbuf) as Bx.
  destruct Cf as (G2 & Lv & Sg & Se).
  destruct Sd as (_ & (_ & _ & Dm) & _).
  split; [unfold rkI; cbn [length Z.of_nat] in Bx; split; [lia|]; split; [lia | lia]|].
  split; [split; [exact (g2_geom _ _ _ G2)|]; unfold LWl; repeat split; lia|].
  split; [exact Hg|].
  split; [intros _; unfold MLc, MLs, MLf; split; [right; exact Dm | intros _; right; exact Dm]|].
  split; [intros L0; lia|].
  split; [destruct (15 <? wbits); [right | left]; exact St|].
  split; [rewrite Eb; reflexivity|].
  split; [exact TOk | exact Wtot].
Qed.

Theorem h_init_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init_k Z_HUFFMAN_ONLY wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X HSt Z_HUFFMAN_ONLY wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hg TOk Hex Hpc.
  assert (Hi : InvI (J_X HSt Z_HUFFMAN_ONLY wbits) t).
  { split; [|exact (x_lksI Z_HUFFMAN_ONLY wbits t fed Ho Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  eapply (init_step_ends (J_X HSt Z_HUFFMAN_ONLY wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex
    | exact Hin | exact Hpc | (eapply jk_x; first [exact m2_keep_h | exact HR | exact Hfl])
    | (eapply jv_x; exact hst_facts)].
Qed.

Theorem r_init_ends : forall wbits fl R, m1_wb_ok wbits -> 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init_k Z_RLE wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X RSt Z_RLE wbits) fl) fl s' x.
Proof.
  intros wbits fl R Hw HR Hfl HRm t fed extra Ho Hg TOk Hex Hpc.
  assert (Hi : InvI (J_X RSt Z_RLE wbits) t).
  { split; [|exact (x_lksI Z_RLE wbits t fed Ho Hg TOk)].
    split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg]. }
  assert (Hin : zs_in (d_strm t) = []) by (destruct Ho as (_ & _ & _ & Ei & _); exact Ei).
  eapply (init_step_ends (J_X RSt Z_RLE wbits) fl R HR Hfl); first [exact HRm | exact Hi | exact Hex
    | exact Hin | exact Hpc | (eapply jk_x; first [exact m2_keep_r | exact HR | exact Hfl])
    | (eapply jv_x; exact rst_facts)].
Qed.
