(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DCallRT — M0 deflate, piece (c), the pure half (              ,           , NEW): one harness deflate()
      call on S5 against the harness model's [ZL2.(D4d14.rt_dcall14 RtDeflate14.deflate)], at window 15 / memLevel 8, any wrapper.

    [rbi s t pre_out pre_in] is J2's r3 between-call relation on the zero-junk S5 state [s] and RT state [t]
    ([dst_rel], RT's [rt_bi_g 15 8],             's [bs_inv], S5's [em_core_bl_w], a status deflate() takes) plus
    M0J.Dinv6's [dinvq6] (D6's pattern: what the memory-side call and the junk relation need).

    [dcall_rbi]: from [rbi], a call with the harness's input [din] (bytes) and room [room], at a flush in IRelCallM5T's
    [m2f] (levels 1-9) or Z_NO_FLUSH / Z_FINISH (level 0), S5's call record is gzio's [DInstance.call_strm] and
    - [rt_dcall t din room flush] returns S5's code, the bytes S5 took ([next_in]) and wrote ([cs_output]);
    - [rbi] holds again, the call's consumed input and output moved into [pre_in] / [pre_out].
    Pieces: [dst_rel_next_call_any] (IRelCallR2's boundary at ANY input: the harness hands deflate() its unread
    input or a fresh piece; the proof never read the extension form), the four RT invariants' next-call lemmas,
    [bs_inv_same], S5SessLem's [em_core_bl_call] through the 15 / 8 w-view, then IRelCallM5B's [m5_call_bs_g]
    (levels 1-9, six flushes) or IRelCallL0T's [m4b_call_l0_g] (level 0, flush 0 / 4; the four marker flushes at level
    0 are the open gap of                               s3), and RtParamsBsD's [deflate_bs].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallL0T
  Core.Bridge.IRelCallM5T Core.Bridge.IRelCallM5B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.IRelCallL0M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzW.DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2Top.S5SessLem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsBs Core.RtParamsBsD Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop Core.ZL2.D4d14
  Core.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkit_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkit_tac.slia_W5R_P_Z_dkit. (* slia pin (
  applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. The boundary at any input *)

Lemma dst_rel_next_call_any : forall s t pre_out pre_in c inp ao,
    dst_rel s t pre_out pre_in ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c inp ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t inp ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))).
Proof.
  intros s t pre_out pre_in c inp ao (Hg & Hl & Hb & Hs & Ht & Hst)
    (Ein & Ebyte & Enext & Eavail & Eout & Eao & Eti & Eto & Ead & Edt) Hlen0 Hlen.
  destruct Hst as (N0 & A0 & NA & B0 & Sl0 & Done0 & Out0 & Ao0 & Ti0 & To0 & Ad0 & Dt0).
  assert (Hzl : Chunk.zlen inp = arr_len (ubsan_halts.Z.DeflateState.cs_input c)).
  { pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input c) 0 (arr_len (ubsan_halts.Z.DeflateState.cs_input
    c))) as L. rewrite Ein in L.
    unfold zlength in L. unfold Chunk.zlen. lia. }
  split; [exact Hg|]. split; [exact Hl|]. split; [exact Hb|]. split; [exact Hs|]. split; [exact Ht|].
  unfold strm_rel. cbn [ubsan_halts.Z.DeflateState.set_strm ubsan_halts.Z.DeflateState.ds_strm next_call_rt
    RtDeflate14.setD_strm RtDeflate14.setZ_availout RtDeflate14.setZ_in RtDeflate14.d_strm
                        RtDeflate14.zs_in RtDeflate14.zs_done RtDeflate14.zs_out RtDeflate14.zs_availout
                          RtDeflate14.zs_totalin RtDeflate14.zs_totalout RtDeflate14.zs_adler
                        RtDeflate14.zs_datatype].
  rewrite Enext, Eavail, Eout, Eao, Eti, Eto, Ead, Edt.
  split; [lia|]. split; [unfold Chunk.zlen; lia|]. split; [lia|]. split; [exact Ebyte|].
  split; [rewrite Hzl; exact Ein|].
  split; [rewrite Done0; cbn [arr_slice arr_slice_nat Z.to_nat]; rewrite app_nil_r; reflexivity|].
  split; [rewrite Out0, app_nil_r; reflexivity|].
  split; [reflexivity|]. split; [exact Ti0|]. split; [exact To0|]. split; [exact Ad0| exact Dt0].
Qed.

Lemma rt_bi_g_next_call : forall t inp ao, rt_bi_g 15 8 t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> rt_bi_g 15 8 (next_call_rt t inp ao).
Proof.
  intros t inp ao Hm Hlen Hti.
  destruct Hm as [[[H|H] L]|[H|H]].
  - left; split; [left; exact (mt_inv_next_call_g 15 8 _ _ ao H Hlen Hti) | exact L].
  - left; split; [right; exact (fin_inv_next_call_g 15 8 _ _ ao H Hlen Hti) | exact L].
  - right; left; exact (mt0_inv_next_call_g 15 8 _ _ ao H Hlen Hti).
  - right; right; exact (fin0_inv_next_call_g 15 8 _ _ ao H Hlen Hti).
Qed.

Lemma bs_inv_next_call : forall t inp ao, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (next_call_rt t inp ao).
Proof. intros t inp ao H. apply (bs_inv_same t); [reflexivity|reflexivity|reflexivity|exact H]. Qed.

Lemma em_core_bl_w_call : forall s c, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_bl_w s ->
  ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) -> ubsan_halts.Z.DeflateState.cs_data_type c =
    ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) ->
  0 <= ubsan_halts.Z.DeflateState.cs_avail_out c < 2 ^ 31 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_bl_w (ubsan_halts.Z.DeflateState.set_strm s c).
Proof.
  intros s c L H Et Ed Ha Hr. apply em_core_bl_to_w.
  apply (S5SessLem.em_core_bl_call s c); [apply em_core_bl_of_w; [exact L|exact H] | exact Et | exact Ed | exact Ha | exact Hr].
Qed.

(** ** 2. The call: levels 1-9 at the six flushes, level 0 at flush 0 / 4 *)

Definition st4 (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/ ubsan_halts.Z.DeflateState.ds_status
    s = ubsan_halts.Z.DeflateState.BUSY_STATE \/ ubsan_halts.Z.DeflateState.ds_status s =
    ubsan_halts.Z.DeflateState.FINISH_STATE
  \/ ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE.

Lemma EP14 : em_pairs_w (2 ^ (8 + 6)).
Proof. apply (em_pairs_w_mono 2048); [cbn; lia | exact em_pairs_w_2048]. Qed.

Theorem m5_call_rbi : forall s t pre_out pre_in flush,
  m2f flush -> (1 <= ubsan_halts.Z.DeflateState.ds_level s \/ flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> RtParamsBs.bs_inv t -> em_core_bl_w s -> st4 s ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ rt_bi_g 15 8 t' /\ RtParamsBs.bs_inv t' /\ em_core_bl_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hlv Hrel Hm Hbs [Hb|H0] Hst Hao Hroom.
  - pose proof (em_core_b_level_g s Hb) as Ls.
    destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    destruct ((m5_call_bs_g 15 8 EP14) s t pre_out pre_in flush Hfl Hrel ((rt_bi_l19_g 15 8) t Hm ltac:(lia))
                Hbs Hb Hst Hao Hroom) as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [|split; [exact (RtDeflate14Facts.deflate_bs flush t code t' E1 Hbs) | left; exact E5]].
    left. split; [exact E4|].
    destruct (dst_rel_geom _ _ _ _ E3) as (Hlev' & _). pose proof (em_core_b_level_g _ E5). lia.
  - assert (Hf : flush = Z_NO_FLUSH \/ flush = Z_FINISH).
    { pose proof (e0w_level s H0) as L0. destruct Hlv as [Hl|Hf]; [lia|exact Hf]. }
    destruct ((m4b_call_l0_g 15 8) s t pre_out pre_in flush Hf Hrel Hm H0 Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [destruct E4 as [E4|E4]; [right; left | right; right]; exact E4|].
    split; [exact (RtDeflate14Facts.deflate_bs flush t code t' E1 Hbs) | right; exact E5].
Qed.

(** ** 3. One harness call *)

(** J2 r3's between-call relation plus D6's invariant, on the zero-junk side *)
Definition rbi (s : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) (pre_out pre_in : list Z) : Prop :=
  dst_rel s t pre_out pre_in /\ rt_bi_g 15 8 t /\ RtParamsBs.bs_inv t /\ em_core_bl_w s /\ st4 s /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinvq6 s.

(** S5's result for the harness call: gzio's call record over the state's own stream *)
Definition dc_res (s : ubsan_halts.Z.DeflateState.deflate_state) (din : list Z) (room flush : Z) :
  ubsan_halts.Z.DeflateState.deflate_state * Z :=
  ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm s (DInstance.call_strm
    (ubsan_halts.Z.DeflateState.ds_strm s) din room)) flush.

Lemma st4_of_dinvq6 : forall x, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinvq6 x -> st4
  x.
Proof.
  intros x ((_ & P & _) & _). unfold st4.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Dp6_pat.pg6_st _ P) as [E|[E|[E|E]]];
    rewrite E;
    [left | right; right; right | right; left | right; right; left]; reflexivity.
Qed.

Theorem dcall_rbi : forall s t pre_out pre_in din room flush,
  rbi s t pre_out pre_in ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  Chunk.zlen din + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f flush -> (1 <= ubsan_halts.Z.DeflateState.ds_level s \/ flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room flush
      = (snd (dc_res s din room flush), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm
        (fst (dc_res s din room flush))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s din room flush))))
    /\ rbi (fst (dc_res s din room flush)) t1 (pre_out ++ ubsan_halts.Z.DeflateState.cs_output
      (ubsan_halts.Z.DeflateState.ds_strm s))
           (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
             (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))).
Proof.
  intros s t pre_out pre_in din room flush (Hrel & Hm & Hbs & Hem & Hst & Hq) Hb Hdl Hroom Hc1 Hc2 Hto Hfl Hlv.
  (* the D6 side first, on the explicit call record: dinvq6 after the call, and the input count *)
  assert (Hzc : DeflateSafe.dcall_wf (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)).
  { unfold DeflateSafe.dcall_wf, DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinvq6_zok s Hq)|]. split;
      [lia|]. split; [lia | exact Hb]. }
  assert (HF5 : 0 <= flush <= Z_BLOCK) by exact (m2f_range flush Hfl).
  assert (HL31 : zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_input]; rewrite (MEntryGz.map_mod_bytes din Hb); exact Hdl).
  assert (HA31 : zc_avail_out (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_avail_out]; lia).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6.dinvq6_core s (DInstance.dcall
    (ubsan_halts.Z.DeflateState.ds_strm s) din room) flush Hq Hzc HF5 HL31 HA31)
    as (Hq1 & _ & Hna & _). cbv zeta in Hq1, Hna.
  change (DeflateState.cstrm_of_call (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room))
    with (DInstance.call_strm (ubsan_halts.Z.DeflateState.ds_strm s) din room) in Hq1, Hna.
  change (zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room))) with (zlength (map (fun
    v => v mod 256) din)) in Hna.
  rewrite (MEntryGz.map_mod_bytes din Hb) in Hna.
  assert (Hlen0 : 0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input (DInstance.call_strm
    (ubsan_halts.Z.DeflateState.ds_strm s) din room))).
  { unfold DInstance.call_strm, DInstance.dcall. cbn [ubsan_halts.Z.DeflateState.cstrm_of_call
    ubsan_halts.Z.DeflateState.cs_input zc_input].
    rewrite arr_len_of_list. apply zlength_nonneg. }
  pose proof (S5SessLem.call_entry_of (ubsan_halts.Z.DeflateState.ds_strm s) din room Hb) as Hce.
  unfold dc_res.
  set (c := DInstance.call_strm (ubsan_halts.Z.DeflateState.ds_strm s) din room) in *.
  pose proof (dst_rel_next_call_any s t pre_out pre_in c din room Hrel Hce Hlen0 Hc1) as Hrel1.
  pose proof (rt_bi_g_next_call t din room Hm Hc1 Hc2) as Hm1.
  pose proof (bs_inv_next_call t din room Hbs) as Hbs1.
  pose proof Hce as (_ & _ & _ & _ & _ & Hca & Hcti & Hct & Hcad & Hcd).
  assert (HLB : ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 16384) by (destruct Hq as ((_ & _ & _ & _ & L & _) & _);
    exact L).
  pose proof (em_core_bl_w_call s c ltac:(rewrite HLB; lia) Hem Hct Hcd ltac:(rewrite Hca; lia)
                ltac:(rewrite Hca; exact Hto)) as Hem1.
  assert (Hao1 : 0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateState.set_strm s c)))
    by (change (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c)) with c; rewrite Hca; lia).
  assert (Hro1 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateState.set_strm s c)) + ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c))
                 + 2 ^ 17 < 2 ^ 64)
    by (change (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c)) with c; rewrite Hct, Hca;
      exact Hto).
  destruct (m5_call_rbi (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t din room) _ _ flush Hfl Hlv Hrel1 Hm1
    Hbs1 Hem1 Hst
              Hao1 Hro1) as (code & t1 & E1 & E2 & E3 & E4 & E5 & E6).
  set (x1 := fst (ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm s c) flush)) in *.
  exists t1. split.
  - unfold D4d14.rt_dcall14.
    change (RtSession.next_call_rt t din room) with (next_call_rt t din room). rewrite E1. cbv beta iota.
    pose proof E3 as (_ & _ & _ & _ & _ & (N1 & A1 & _ & _ & Sl1 & _ & Out1 & _)).
    destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Out0 & _)).
    assert (Ein1 : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)) = ubsan_halts.Z.DeflateState.cs_avail_in
      (ubsan_halts.Z.DeflateState.ds_strm x1)).
    { rewrite <- Sl1.
      pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm x1))
        (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x1))
                    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x1))) as LL.
      unfold zlength in LL. unfold Chunk.zlen. lia. }
    assert (Eu : Chunk.zlen din - ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x1) =
      ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x1))
      by (unfold Chunk.zlen; unfold zlength in Hna; lia).
    assert (Em : skipn (length (RtDeflate14.zs_out (RtDeflate14.d_strm t))) (RtDeflate14.zs_out (RtDeflate14.d_strm t1))
                 = ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm x1)).
    { rewrite Out1, Out0. apply S5SessLem.skipn_app_exact. reflexivity. }
    rewrite Ein1, Eu, Em, <- E2. reflexivity.
  - split; [exact E3|]. split; [exact E4|]. split; [exact E5|]. split; [exact E6|].
    split; [exact (st4_of_dinvq6 _ Hq1) | exact Hq1].
Qed.

(** ** 4. r2 (                     ): level 0 at every m2f flush, through             's IRelCallL0M (window IK) *)

Theorem m5_call_rbi_all : forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> RtParamsBs.bs_inv t -> em_core_bl_w s -> st4 s ->
  0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
    /\ rt_bi_g 15 8 t' /\ RtParamsBs.bs_inv t' /\ em_core_bl_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hm Hbs [Hb|H0] Hst Hao Hroom.
  - exact (m5_call_rbi s t pre_out pre_in flush Hfl (or_introl (proj1 (em_core_b_level_g s Hb))) Hrel Hm Hbs
             (or_introl Hb) Hst Hao Hroom).
  - destruct ((IRelCallL0M.m4b_call_l0m_g 15 8) s t pre_out pre_in flush Hfl Hrel Hm H0 Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [destruct E4 as [E4|E4]; [right; left | right; right]; exact E4|].
    split; [exact (RtDeflate14Facts.deflate_bs flush t code t' E1 Hbs) | right; exact E5].
Qed.

(** [dcall_rbi] at every m2f flush and every level (r2: no level premise; generated from [dcall_rbi] by
                        , which only drops the premise and calls [m5_call_rbi_all]) *)
Theorem dcall_rbi_all : forall s t pre_out pre_in din room flush,
  rbi s t pre_out pre_in ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  Chunk.zlen din + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f flush ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room flush
      = (snd (dc_res s din room flush), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm
        (fst (dc_res s din room flush))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s din room flush))))
    /\ rbi (fst (dc_res s din room flush)) t1 (pre_out ++ ubsan_halts.Z.DeflateState.cs_output
      (ubsan_halts.Z.DeflateState.ds_strm s))
           (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
             (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))).
Proof.
  intros s t pre_out pre_in din room flush (Hrel & Hm & Hbs & Hem & Hst & Hq) Hb Hdl Hroom Hc1 Hc2 Hto Hfl.
  (* the D6 side first, on the explicit call record: dinvq6 after the call, and the input count *)
  assert (Hzc : DeflateSafe.dcall_wf (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)).
  { unfold DeflateSafe.dcall_wf, DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6.dinvq6_zok s Hq)|]. split;
      [lia|]. split; [lia | exact Hb]. }
  assert (HF5 : 0 <= flush <= Z_BLOCK) by exact (m2f_range flush Hfl).
  assert (HL31 : zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_input]; rewrite (MEntryGz.map_mod_bytes din Hb); exact Hdl).
  assert (HA31 : zc_avail_out (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_avail_out]; lia).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6.dinvq6_core s (DInstance.dcall
    (ubsan_halts.Z.DeflateState.ds_strm s) din room) flush Hq Hzc HF5 HL31 HA31)
    as (Hq1 & _ & Hna & _). cbv zeta in Hq1, Hna.
  change (DeflateState.cstrm_of_call (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room))
    with (DInstance.call_strm (ubsan_halts.Z.DeflateState.ds_strm s) din room) in Hq1, Hna.
  change (zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room))) with (zlength (map (fun
    v => v mod 256) din)) in Hna.
  rewrite (MEntryGz.map_mod_bytes din Hb) in Hna.
  assert (Hlen0 : 0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input (DInstance.call_strm
    (ubsan_halts.Z.DeflateState.ds_strm s) din room))).
  { unfold DInstance.call_strm, DInstance.dcall. cbn [ubsan_halts.Z.DeflateState.cstrm_of_call
    ubsan_halts.Z.DeflateState.cs_input zc_input].
    rewrite arr_len_of_list. apply zlength_nonneg. }
  pose proof (S5SessLem.call_entry_of (ubsan_halts.Z.DeflateState.ds_strm s) din room Hb) as Hce.
  unfold dc_res.
  set (c := DInstance.call_strm (ubsan_halts.Z.DeflateState.ds_strm s) din room) in *.
  pose proof (dst_rel_next_call_any s t pre_out pre_in c din room Hrel Hce Hlen0 Hc1) as Hrel1.
  pose proof (rt_bi_g_next_call t din room Hm Hc1 Hc2) as Hm1.
  pose proof (bs_inv_next_call t din room Hbs) as Hbs1.
  pose proof Hce as (_ & _ & _ & _ & _ & Hca & Hcti & Hct & Hcad & Hcd).
  assert (HLB : ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 16384) by (destruct Hq as ((_ & _ & _ & _ & L & _) & _);
    exact L).
  pose proof (em_core_bl_w_call s c ltac:(rewrite HLB; lia) Hem Hct Hcd ltac:(rewrite Hca; lia)
                ltac:(rewrite Hca; exact Hto)) as Hem1.
  assert (Hao1 : 0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateState.set_strm s c)))
    by (change (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c)) with c; rewrite Hca; lia).
  assert (Hro1 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateState.set_strm s c)) + ubsan_halts.Z.DeflateState.cs_avail_out
    (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c))
                 + 2 ^ 17 < 2 ^ 64)
    by (change (ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.DeflateState.set_strm s c)) with c; rewrite Hct, Hca;
      exact Hto).
  destruct (m5_call_rbi_all (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t din room) _ _ flush Hfl Hrel1 Hm1
    Hbs1 Hem1 Hst
              Hao1 Hro1) as (code & t1 & E1 & E2 & E3 & E4 & E5 & E6).
  set (x1 := fst (ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm s c) flush)) in *.
  exists t1. split.
  - unfold D4d14.rt_dcall14.
    change (RtSession.next_call_rt t din room) with (next_call_rt t din room). rewrite E1. cbv beta iota.
    pose proof E3 as (_ & _ & _ & _ & _ & (N1 & A1 & _ & _ & Sl1 & _ & Out1 & _)).
    destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Out0 & _)).
    assert (Ein1 : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)) = ubsan_halts.Z.DeflateState.cs_avail_in
      (ubsan_halts.Z.DeflateState.ds_strm x1)).
    { rewrite <- Sl1.
      pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm x1))
        (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x1))
                    (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x1))) as LL.
      unfold zlength in LL. unfold Chunk.zlen. lia. }
    assert (Eu : Chunk.zlen din - ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm x1) =
      ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm x1))
      by (unfold Chunk.zlen; unfold zlength in Hna; lia).
    assert (Em : skipn (length (RtDeflate14.zs_out (RtDeflate14.d_strm t))) (RtDeflate14.zs_out (RtDeflate14.d_strm t1))
                 = ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm x1)).
    { rewrite Out1, Out0. apply S5SessLem.skipn_app_exact. reflexivity. }
    rewrite Ein1, Eu, Em, <- E2. reflexivity.
  - split; [exact E3|]. split; [exact E4|]. split; [exact E5|]. split; [exact E6|].
    split; [exact (st4_of_dinvq6 _ Hq1) | exact Hq1].
Qed.
