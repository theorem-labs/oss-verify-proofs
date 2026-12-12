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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallC IRelCallR2 IRelCallL0
  IRelCallL0T IRelCallM5T IRelCallM5B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge Require IRelCallL0M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW Require DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2Top Require S5SessLem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsBs ubsan_halts.RtParamsBsD plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require D4dLoop D4d14 RtDeflate14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pat.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module D6P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_pat.
Module DI6 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6.
Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.DInstance.

(** ** 1. The boundary at any input *)

Lemma dst_rel_next_call_any : forall s t pre_out pre_in c inp ao,
    dst_rel s t pre_out pre_in ->
    call_entry (DS.ds_strm s) c inp ao ->
    0 <= arr_len (DS.cs_input c) ->
    Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
    dst_rel (DS.set_strm s c) (next_call_rt t inp ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s))).
Proof.
  intros s t pre_out pre_in c inp ao (Hg & Hl & Hb & Hs & Ht & Hst)
    (Ein & Ebyte & Enext & Eavail & Eout & Eao & Eti & Eto & Ead & Edt) Hlen0 Hlen.
  destruct Hst as (N0 & A0 & NA & B0 & Sl0 & Done0 & Out0 & Ao0 & Ti0 & To0 & Ad0 & Dt0).
  assert (Hzl : Chunk.zlen inp = arr_len (DS.cs_input c)).
  { pose proof (arr_slice_length (DS.cs_input c) 0 (arr_len (DS.cs_input c))) as L. rewrite Ein in L.
    unfold zlength in L. unfold Chunk.zlen. lia. }
  split; [exact Hg|]. split; [exact Hl|]. split; [exact Hb|]. split; [exact Hs|]. split; [exact Ht|].
  unfold strm_rel. cbn [DS.set_strm DS.ds_strm next_call_rt RD.setD_strm RD.setZ_availout RD.setZ_in RD.d_strm
                        RD.zs_in RD.zs_done RD.zs_out RD.zs_availout RD.zs_totalin RD.zs_totalout RD.zs_adler
                        RD.zs_datatype].
  rewrite Enext, Eavail, Eout, Eao, Eti, Eto, Ead, Edt.
  split; [lia|]. split; [unfold Chunk.zlen; lia|]. split; [lia|]. split; [exact Ebyte|].
  split; [rewrite Hzl; exact Ein|].
  split; [rewrite Done0; cbn [arr_slice arr_slice_nat Z.to_nat]; rewrite app_nil_r; reflexivity|].
  split; [rewrite Out0, app_nil_r; reflexivity|].
  split; [reflexivity|]. split; [exact Ti0|]. split; [exact To0|]. split; [exact Ad0| exact Dt0].
Qed.

Lemma rt_bi_g_next_call : forall t inp ao, rt_bi_g 15 8 t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> rt_bi_g 15 8 (next_call_rt t inp ao).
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

Lemma em_core_bl_w_call : forall s c, 2048 <= DS.ds_lit_bufsize s -> em_core_bl_w s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_bl_w (DS.set_strm s c).
Proof.
  intros s c L H Et Ed Ha Hr. apply em_core_bl_to_w.
  apply (S5SessLem.em_core_bl_call s c); [apply em_core_bl_of_w; [exact L|exact H] | exact Et | exact Ed | exact Ha | exact Hr].
Qed.

(** ** 2. The call: levels 1-9 at the six flushes, level 0 at flush 0 / 4 *)

Definition st4 (s : DS.deflate_state) : Prop :=
  DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE
  \/ DS.ds_status s = DS.GZIP_STATE.

Lemma EP14 : em_pairs_w (2 ^ (8 + 6)).
Proof. apply (em_pairs_w_mono 2048); [cbn; lia | exact em_pairs_w_2048]. Qed.

Theorem m5_call_rbi : forall s t pre_out pre_in flush,
  m2f flush -> (1 <= DS.ds_level s \/ flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> RtParamsBs.bs_inv t -> em_core_bl_w s -> st4 s ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ rt_bi_g 15 8 t' /\ RtParamsBs.bs_inv t' /\ em_core_bl_w (fst (SDfl.deflate_core s flush)).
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
Definition rbi (s : DS.deflate_state) (t : RD.DSt) (pre_out pre_in : list Z) : Prop :=
  dst_rel s t pre_out pre_in /\ rt_bi_g 15 8 t /\ RtParamsBs.bs_inv t /\ em_core_bl_w s /\ st4 s /\ DI6.dinvq6 s.

(** S5's result for the harness call: gzio's call record over the state's own stream *)
Definition dc_res (s : DS.deflate_state) (din : list Z) (room flush : Z) : DS.deflate_state * Z :=
  SDfl.deflate_core (DS.set_strm s (DIn.call_strm (DS.ds_strm s) din room)) flush.

Lemma st4_of_dinvq6 : forall x, DI6.dinvq6 x -> st4 x.
Proof.
  intros x ((_ & P & _) & _). unfold st4.
  destruct (D6P.pg6_st _ P) as [E|[E|[E|E]]]; rewrite E;
    [left | right; right; right | right; left | right; right; left]; reflexivity.
Qed.


(** ** 4. r2 (                     ): level 0 at every m2f flush, through             's IRelCallL0M (window IK) *)

Theorem m5_call_rbi_all : forall s t pre_out pre_in flush,
  m2f flush ->
  dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> RtParamsBs.bs_inv t -> em_core_bl_w s -> st4 s ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ rt_bi_g 15 8 t' /\ RtParamsBs.bs_inv t' /\ em_core_bl_w (fst (SDfl.deflate_core s flush)).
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
