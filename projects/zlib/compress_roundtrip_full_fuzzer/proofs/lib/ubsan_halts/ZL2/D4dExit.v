(** * ZL2.D4dExit —        D4d: the harness's dstep_only at RT's deflate is D4dLoop's rt_dstep, and a break lands in
      the class's open state again.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [dstep_rt]: at any zops record whose deflate call is [rt_dcall] (RT's deflate on the harness's call shape),
      RtGlueIface's [dstep_only] is [rt_dstep].
    - [sf0_break] / [l0_break]: a step that breaks (StepOut at DXBreak) ends in the class's open state with no input
      left, so the next step starts where the class's step theorem applies (room left; the flush was not Z_FINISH). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts Require RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv plain_halts.J2M2.M2Open plain_halts.J2M2.M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2KitHR plain_halts.J2M2.M2KitHRK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_halts.ZL2.D4dLoop ubsan_halts.ZL2.D4dDrain2 ubsan_halts.ZL2.D4dKeep ubsan_halts.ZL2.D4dHC ubsan_halts.ZL2.D4dSF0 ubsan_halts.ZL2.D4dL0
  ubsan_halts.ZL2.D4dHR.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma dstep_rt : forall IS di de dti dto ii ic ie iti ito cb cc cu fuel s din fl room stall,
  dstep_only (mkZops DSt IS di rt_dcall de dti dto ii ic ie iti ito cb cc cu) fuel s din fl room stall
  = rt_dstep fuel s din fl room stall.
Proof.
  intros IS di de dti dto ii ic ie iti ito cb cc cu fuel.
  induction fuel as [|n IH]; intros s din fl room stall; [reflexivity|].
  cbn [dstep_only rt_dstep d_call].
  destruct (rt_dcall s din room fl) as [[[ret s1] used] made].
  destruct (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code);
    cbn [rbind]; try reflexivity.
  rewrite ?IH. reflexivity.
Qed.

(** The break's end state: BUSY, so the open disjunct of the session invariant *)
Lemma brk_busy : forall J fl s', StepOut (InvC J fl) fl s' DXBreak -> d_status s' = BUSY_STATE.
Proof.
  intros J fl s' ((_ & (_ & _ & _ & _ & _ & _ & F & B & _)) & Hb & _ & _).
  destruct (Hb eq_refl) as (_ & _ & Nf).
  destruct B as [B|B]; [exact B|]. exfalso. exact (Nf (proj1 (F B))).
Qed.

(** The counters at the step's end: total_out is |out| and total_in is |done| *)
Lemma step_cnt : forall J fl s' x, StepOut (InvC J fl) fl s' x ->
  zs_totalout (d_strm s') = zlen (zs_out (d_strm s')) /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s')).
Proof. intros J fl s' x ((_ & (_ & _ & _ & _ & _ & _ & _ & _ & To & Ti)) & _). split; [exact To | exact Ti]. Qed.

Theorem sf0_break : forall wbits fl s', StepOut (InvC (J_SF0 wbits) fl) fl s' DXBreak ->
  (exists fed hdr its slid Ins toks, m2_open_w wbits s' fed hdr its slid Ins toks)
  /\ RtParamsMl.ml_ok s' /\ GS (d_cfg s') /\ zs_in (d_strm s') = [] /\ zs_availout (d_strm s') <> 0 /\ fl <> Z_FINISH.
Proof.
  intros wbits fl s' H. pose proof (brk_busy _ _ _ H) as Bu.
  destruct H as ((((fed & (_ & Hs)) & Hm & Hg) & _) & Hb & _ & _).
  destruct (Hb eq_refl) as (I0 & A0 & Nf).
  split; [|split; [exact Hm|]; split; [exact Hg|]; split; [exact I0|]; split; [exact A0 | exact Nf]].
  destruct Hs as [Hi | [Ho | [Hc | [Hf | Hd]]]].
  - exfalso. destruct Hi as (S & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - destruct Ho as (hdr & its & slid & Ins & toks & Hw). exists fed, hdr, its, slid, Ins, toks. exact Hw.
  - exfalso. destruct Hc as (hdr & its & evf & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.

Theorem l0_break : forall wbits fl s', StepOut (InvC (J_L0 wbits) fl) fl s' DXBreak ->
  (exists fed, m2_open0 wbits s' fed) /\ zs_in (d_strm s') = [] /\ zs_availout (d_strm s') <> 0 /\ fl <> Z_FINISH.
Proof.
  intros wbits fl s' H. pose proof (brk_busy _ _ _ H) as Bu.
  destruct H as ((((fed & (_ & Hs)) & Hg) & _) & Hb & _ & _).
  destruct (Hb eq_refl) as (I0 & A0 & Nf).
  split; [|split; [exact I0|]; split; [exact A0 | exact Nf]].
  destruct Hs as [Hi | [Ho | [Hc | [Hf | Hd]]]].
  - exfalso. destruct Hi as ((S & _) & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - exists fed. exact Ho.
  - exfalso. destruct Hc as (hdr & its & fin & b0 & o0 & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.

Theorem x_break : forall CSt X wbits fl s', StepOut (InvC (J_X CSt X wbits) fl) fl s' DXBreak ->
  (exists fed hdr its slid Ins toks, ow CSt X wbits s' fed hdr its slid Ins toks)
  /\ GS (d_cfg s') /\ zs_in (d_strm s') = [] /\ zs_availout (d_strm s') <> 0 /\ fl <> Z_FINISH.
Proof.
  intros CSt X wbits fl s' H. pose proof (brk_busy _ _ _ H) as Bu.
  destruct H as ((((fed & (_ & Hs)) & Hg) & _) & Hb & _ & _).
  destruct (Hb eq_refl) as (I0 & A0 & Nf).
  split; [|split; [exact Hg|]; split; [exact I0|]; split; [exact A0 | exact Nf]].
  destruct Hs as [Hi | [Ho | [Hc | [Hf | Hd]]]].
  - exfalso. destruct Hi as (S & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - destruct Ho as (hdr & its & slid & Ins & toks & Hw). exists fed, hdr, its, slid, Ins, toks. exact Hw.
  - exfalso. destruct Hc as (hdr & its & evf & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.
