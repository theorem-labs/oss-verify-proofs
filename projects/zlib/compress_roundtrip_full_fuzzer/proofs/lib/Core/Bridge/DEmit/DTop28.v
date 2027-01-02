(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            C2Eq at 1.4 (         ):               's         text (        ); the entry equation restated for 1.4's RD = RtDeflate14 (rt_zr_deflate_eq_rt + D4d14's TwArm). *)
(** * Bridge.DEmit.DTop28 — c2_eq piece (b) (              ,           , NEW): compress_fuzzer's DTop (        ) at
    inputs up to 2^28 (BrCompressCall28 below); the rest of this header is DTop's.

    Group D's deliverable: [IBoundary.BrCompressCall].

    The harness's first compress call is one [deflate_m] on S5's fresh state ([zdc_init level])
    with the whole input, [avail_out = compressBound] and [Z_FINISH]; RT's [zr_deflate] is one
    [deflate 4] on [defl_new level 8 15 8 0] with the same input and room.  When RT's call
    returns [Z_STREAM_END] with bytes [enc], S5's returns [Z_STREAM_END] and the same bytes:

    - entry: group M's [dm_entry] relates the two entry states ([dst_rel] with no earlier
      output, [mt_inv]); S5's entry facts are its own ([dinitC_fields], [SV_entry], [dreach]);
    - the call: pair D7 ([BrDeflate.br_deflate_entry]) gives the same return code and the same
      output;
    - S5's consumed count, [total_out] and byte range come from S5's own call contract
      ([DeflateTaintTop.deflate_m_facts]).

    Kernel cost: every unfolding of a harness-level call is stated once over ABSTRACT states
    ([rt_zr_deflate_eq], [zdc_deflate_eq], [deflate_m_eq]) and used by [rewrite]; the fresh
    states are opaque here, so no conversion evaluates a model on them (the ITop pitfall).

    Inputs, all cited directly: port-small's D9 ([DZHeader]) and D13
    ([DStoredIface.br_deflate_stored], closed by [DStored]), pc-deflate's live-symbols
    trailer ([DZTrailLive]), group M's [DMatchIface] and the closed group D pairs. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI6
  ubsan_halts.Z.DeflateTaintTop ubsan_halts.Z.DeflateTaintCall ubsan_halts.Z.ZTaintC ubsan_halts.Z.ZApiOkC
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.HarnessCompress ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IProbe Core.Bridge.C2Bound28.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface
  Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.BrBlocks Core.Bridge.DEmit.BrDeflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchIface
  Core.Bridge.DMatch.MEntry28.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* The fresh states are computed constants; facts about them are S5's own lemmas. *)
Local Strategy opaque [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dsC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC].

(* ------------------------------------------------------------------------- *)
(* 1.  The calls, unfolded once over abstract states                         *)
(* ------------------------------------------------------------------------- *)


Lemma rt_zr_deflate_eq_rt : forall level data t,
  IProbe.rt_entry level data = Some t -> 0 <= zlength data < 2 ^ 60 ->
  ZRepro.zr_deflate level 15 data
  = match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.deflate 4 t with
    | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DfRet code t2 => if Z.eqb code
      Base.Z_STREAM_END then Some
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.zs_out
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.d_strm t2)) else None
    | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DfUnmodelled => None
    end.
Proof.
  intros level data t Et Hlen.
  unfold IProbe.rt_entry in Et. cbv zeta in Et. unfold ZRepro.zr_deflate.
  change ZRepro.ZR_STRATEGY with 0.
  destruct (RtDeflate14.defl_new level 8 15 8 0) as [t0|] eqn:E0; rewrite ?E0 in Et; [|discriminate Et].
  injection Et as <-.
  change (Chunk.zlen data) with (zlength data).
  rewrite <- (dm_compress_bound (zlength data) Hlen).
  reflexivity.
Qed.

(** unit-d           , C2Eq at 1.4 (         ): at 1.4 [RD] (Bridge.IRelDefl) is ZL2.RtDeflate14, RT's deflate with the 1.4
    twin, while [ZRepro.zr_deflate] runs RT's own [deflate]. They agree off D4d14's one arm [TwArm] (RT answers Z_OK on a
    finished raw stream), and a call [zr_deflate] answers [Some] from is a Z_STREAM_END call, never that arm. *)
Lemma rt_zr_deflate_eq : forall level data t enc,
  IProbe.rt_entry level data = Some t -> 0 <= zlength data < 2 ^ 60 ->
  ZRepro.zr_deflate level 15 data = Some enc ->
  match RtDeflate14.deflate 4 t with
  | RtDeflate14.DfRet code t2 => if Z.eqb code Base.Z_STREAM_END then Some (RtDeflate14.zs_out (RtDeflate14.d_strm t2))
    else None
  | RtDeflate14.DfUnmodelled => None
  end = Some enc.
Proof.
  intros level data t enc Et Hlen Hz.
  rewrite (rt_zr_deflate_eq_rt level data t Et Hlen) in Hz.
  assert (NT : ~ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4d14.TwArm
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4d14Twin.deflate14c 4 t).
  { intros (_ & t1 & lf & E1 & _). rewrite E1 in Hz. cbv beta iota in Hz.
    match type of Hz with context [Z.eqb ?a ?b] =>
      destruct (Z.eqb_spec a b) as [EE|_]; [exfalso; cbv in EE; discriminate EE| discriminate Hz] end. }
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtDeflate14.deflate_same 4 t NT). exact Hz.
Qed.

Lemma zdc_deflate_eq : forall data ds dz aout,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zdc_deflate data (ZApiInst.mkDZ ds
    dz) aout 4
  = (let '(s', rc) := ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm ds
    (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data aout dz))) 4 in
     (ZApiInst.mkDZ s' (zr_strm (ubsan_halts.Z.DeflateState.zret_of_cs (ubsan_halts.Z.DeflateState.ds_strm s') rc)),
       ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s'),
      ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s'), rc)).
Proof.
  intros data ds dz aout. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zdc_deflate,
    ubsan_halts.Z.Deflate.deflate_m. cbn [ZApiInst.dz_s ZApiInst.dz_z].
  destruct (ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm ds
    (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data aout dz))) 4) as [s' rc].
  reflexivity.
Qed.

Lemma deflate_m_eq : forall ds zc,
  ubsan_halts.Z.Deflate.deflate_m ds zc 4
  = (let '(s', rc) := ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm ds
    (ubsan_halts.Z.DeflateState.cstrm_of_call zc)) 4 in
     (s', ubsan_halts.Z.DeflateState.zret_of_cs (ubsan_halts.Z.DeflateState.ds_strm s') rc)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The entry states                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma s5_entry_fields : forall level data, 0 <= level <= 9 ->
  ubsan_halts.Z.DeflateState.ds_status (IProbe.s5_entry level data) = ubsan_halts.Z.DeflateState.INIT_STATE /\
    ubsan_halts.Z.DeflateState.ds_pending (IProbe.s5_entry level data) = 0
  /\ ubsan_halts.Z.DeflateState.ds_lookahead (IProbe.s5_entry level data) = 0
  /\ ubsan_halts.Z.DeflateState.ds_strstart (IProbe.s5_entry level data) = 0 /\
    ubsan_halts.Z.DeflateState.ds_block_start (IProbe.s5_entry level data) = 0.
Proof.
  intros level data Hl. unfold IProbe.s5_entry. cbv zeta. autorewrite with s5f_strm.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZTaintC.dsC_of level Hl).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZTaintC.dinitC_fields (fun _ =>
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.g0) level Hl) as F. cbv zeta in
    F.
  destruct F as (Hst & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Hss & Hbs & Hla & _).
  split; [exact Hst|]. split; [exact Hp|]. split; [exact Hla|]. split; [exact Hss | exact Hbs].
Qed.

(** RT's fresh trees state ([tr_init ts_new]): no symbols, an empty bit buffer. *)
Lemma rt_entry_ts : forall level data t,
  IProbe.rt_entry level data = Some t ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts t) = 0 /\ ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) =
    0.
Proof.
  intros level data t E. unfold IProbe.rt_entry in E. cbv zeta in E.
  destruct (RtDeflate14.defl_new level 8 15 8 0) as [t0|] eqn:E0; rewrite ?E0 in E; [|discriminate E].
  injection E as <-. cbn [RtDeflate14.setD_strm RtDeflate14.d_ts].
  unfold RtDeflate14.defl_new in E0.
  destruct (Chunk.defl_init2 level 8 15 8 0) as [g|] eqn:E1; rewrite ?E1 in E0; [|discriminate E0].
  injection E0 as <-. cbn [RtDeflate14.deflate_reset RtDeflate14.d_ts]. vm_compute. split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The deliverable                                                       *)
(* ------------------------------------------------------------------------- *)

(** The deliverable at compress2's cap (2^28 bytes): compress_fuzzer's IBoundary.BrCompressCall text with the
    input bound 1048573 replaced by 268435456 (                         , c2_eq). *)
Definition BrCompressCall28 : Prop :=
  forall level data enc,
    0 <= level <= 9 -> Forall (fun b => 0 <= b < 256) data -> ZIface.zlength data <= 268435456 ->
    ZRepro.zr_deflate level 15 data = Some enc ->
    let '(ds', consumed, out, rc) :=
      ZApiInstC.zdc_deflate data (ZApiInstC.zdc_init level)
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.compressBound_m (ZIface.zlength
          data)) 4 in
    out = enc /\ rc = 1 /\ 0 <= consumed <= ZIface.zlength data
    /\ ZIface.zs_total_out (ZApiInst.dz_z ds') = ZIface.zlength out
    /\ Forall (fun b => 0 <= b < 256) out
    /\ ZIface.zlength out <=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.compressBound_m (ZIface.zlength
      data).

Theorem br_compress_call28 : BrCompressCall28.
Proof.
  intros level data enc Hl Hb Hlen Hrt.
  assert (Hn0 : 0 <= zlength data) by (unfold zlength; lia).
  destruct (C2Bound28.cb_value28 (zlength data) ltac:(lia)) as [Hcb Hcbb].
  (* RT: the entry state and the call *)
  destruct (m_entry28 level data Hl Hb Hlen) as (t & Et & Hrel & _ & Hmt).
  pose proof (rt_zr_deflate_eq level data t enc Et ltac:(lia) Hrt) as Hrt'. clear Hrt. rename Hrt' into Hrt.
  (* S5: the entry state *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZTaintC.DCALL_initC (fun _ =>
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.g0) (fun _ =>
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessSmall.g0) level Hl) as (_ & _ & _ &
    Hreach & _).
  rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZTaintC.dsC_of level Hl) in Hreach.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiOkC.dzC_scalars level Hl) as (_ &
    TO & ZOK).
  assert (Hzc : ubsan_halts.Z.DeflateSafe.dcall_wf (mkZCall data (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level))).
  { unfold ubsan_halts.Z.DeflateSafe.dcall_wf. cbn [zc_strm zc_avail_out zc_input].
    split; [exact ZOK|]. split; [rewrite Hcb; lia|]. split; [lia | exact Hb]. }
  pose proof (ubsan_halts.Z.RefDeflSafeI2.C0OK'_of_call _ Hzc) as HC0.
  assert (HDC : ubsan_halts.Z.RefDeflSafeI1.DC (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data
    (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level)))
                       (IProbe.s5_entry level data)).
  { unfold IProbe.s5_entry. cbv zeta.
    split; [apply ubsan_halts.Z.RefDeflSafeI1.DD_set_strm,
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeI6.dreach_DD _ Hreach) | apply
      ubsan_halts.Z.RefDeflSafeI1.SV_entry, Hzc]. }
  destruct (s5_entry_fields level data Hl) as (Hinit & Hp & Hla & Hss & Hbs).
  destruct (rt_entry_ts level data t Et) as [Hsn Hbv].
  rewrite <- (dst_rel_symnext _ _ _ _ Hrel) in Hsn. rewrite <- (dst_rel_bivalid _ _ _ _ Hrel) in Hbv.
  assert (Hroom : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data
    (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level)))
                  + ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data
                    (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level)))
                  + 2 ^ 17 < 2 ^ 64)
    by (cbn [ubsan_halts.Z.DeflateState.cstrm_of_call ubsan_halts.Z.DeflateState.cs_total_out
      ubsan_halts.Z.DeflateState.cs_avail_out zc_strm zc_avail_out]; rewrite TO, Hcb; lia).
  assert (Hao : 0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data
    (ubsan_halts.Z.Deflate.compressBound_m (zlength data))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level))))
    by (cbn [ubsan_halts.Z.DeflateState.cstrm_of_call ubsan_halts.Z.DeflateState.cs_avail_out zc_avail_out]; rewrite
      Hcb; lia).
  (* pair D7 *)
  destruct (br_deflate_entry _ (IProbe.s5_entry level data) t [] [] HC0 eq_refl HDC Hroom Hao Hinit Hp Hsn Hla Hbv
              Hss Hbs Hrel Hmt)
    as (code & t' & Edf & Hcode & Hstrm).
  rewrite Edf in Hrt. cbv beta iota in Hrt. revert Hrt.
  destruct (Z.eqb code Base.Z_STREAM_END) eqn:Ecode; intros Hrt; [|discriminate Hrt].
  apply Z.eqb_eq in Ecode. injection Hrt as Henc.
  (* S5: the call's own contract *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateTaintTop.deflate_m_facts _ _
    4 Hreach Hzc ltac:(lia)) as Hf. cbv zeta in Hf.
  rewrite deflate_m_eq in Hf.
  change (ubsan_halts.Z.DeflateState.set_strm
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dsC level)
            (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data (ubsan_halts.Z.Deflate.compressBound_m (zlength
              data)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC
              level))))
    with (IProbe.s5_entry level data) in Hf.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zdc_init level) with
    (ZApiInst.mkDZ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dsC level)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC level)).
  rewrite zdc_deflate_eq.
  change (ubsan_halts.Z.DeflateState.set_strm
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dsC level)
            (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall data (ubsan_halts.Z.Deflate.compressBound_m (zlength
              data)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.HarnessCompress.dzC
              level))))
    with (IProbe.s5_entry level data).
  destruct (ubsan_halts.Z.Deflate.deflate_core (IProbe.s5_entry level data) 4) as [s' rc] eqn:Ec.
  rewrite ?Ec in Hf, Hcode, Hstrm.
  cbn [fst snd] in Hcode, Hstrm, Hf.
  cbn [ubsan_halts.Z.DeflateState.zret_of_cs ubsan_halts.Z.DeflateState.zstrm_of_cs zr_output zr_consumed zr_strm
    zc_input zc_avail_out zc_strm zs_total_out] in Hf.
  destruct Hf as (_ & Hol & Hcons & Htot & Hbytes).
  unfold strm_rel in Hstrm. cbv zeta in Hstrm. destruct Hstrm as (_ & _ & _ & _ & _ & _ & Hout & _).
  cbv beta iota zeta.
  cbn [ZApiInst.dz_z ubsan_halts.Z.DeflateState.zret_of_cs ubsan_halts.Z.DeflateState.zstrm_of_cs zr_strm zs_total_out].
  split; [rewrite <- Henc, Hout; reflexivity|].
  split; [rewrite Hcode, Ecode; reflexivity|].
  split; [exact Hcons|].
  split; [rewrite Htot, TO, Z.add_0_l; apply wrap64_id; rewrite Hcb in Hol; lia|].
  split; [exact Hbytes | lia].
Qed.

