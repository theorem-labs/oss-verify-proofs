(** * M0J.DCallRTG — M0 deflate at every deflateInit2 geometry (              ,           , r1, NEW): one harness
    deflate() call on S5 against [ZL2.(D4d14.rt_dcall14 RtDeflate14.deflate)], at RT geometry (w, m) (any [geom_ok w m]: windowBits 9..15,
    memLevel 1..9), any wrapper, every m2f flush, every level.

    [rbiG w m] is M0J.DCallRT's [rbi] at RT's [rt_bi_g w m] with [Dinv6G.dinvq6G] in place of [dinvq6].
    [dcall_rbiG] is DCallRT.dcall_rbi_all (B4 form: the per-call input bound) at (w, m), from the bridge's G forms,
    none of which reads a lit_bufsize floor:
    - IRelCallM5B.m5_call_bs_g w m (levels 1..9, its em_pairs_w (2 ^ (m + 6)) from DEmitIfaceGHLB.em_pairs_w_128 by
      em_pairs_w_mono), IRelCallL0M.m4b_call_l0m_g w m (level 0, every m2f flush);
    - the emitter across the call boundary at the _w forms ([em_core_bl_w_callG]: S5SessLem.em_core_bl_call without
      its 2048 floor);
    - the RT invariants at a call boundary ([rt_bi_g_next_call_wm]: the B4 _g lemmas of IRelCallR2 / IRelCallL0).
    The S5 side is DJunk6G.dinvq6G_core (             Dp6_pathiG and K3 G, main kit names).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require DEmitIfaceGHLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0
  asan_agrees.Bridge.IRelCallL0T asan_agrees.Bridge.IRelCallM5T asan_agrees.Bridge.IRelCallM5B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require IRelCallL0M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW Require DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.J2Top Require S5SessLem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsBs plain_halts.RtParamsBsD plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4dLoop D4d14 RtDeflate14 RtDeflate14Facts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2D6.Dp6_pat.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.slia_W5R_P_Z_dkit. (* slia pin (        applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Dinv6G expanded *)
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module DInG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance expanded *)

(** J2 r3's between-call relation at RT geometry (w, m), plus D6's invariant at every geometry *)
Definition rbiG (w m : Z) (s : DS.deflate_state) (t : RD.DSt) (pre_out pre_in : list Z) : Prop :=
  dst_rel s t pre_out pre_in /\ rt_bi_g w m t /\ RtParamsBs.bs_inv t /\ em_core_bl_w s /\ st4 s /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G s.

(** the call step rbiG must provide: DCallRT.dcall_rbi_all at (w, m), with B4 per-call input bound *)
Definition DCALL_RBIG : Prop := forall w m s t pre_out pre_in din room flush,
  geom_ok w m -> rbiG w m s t pre_out pre_in ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  Chunk.zlen din + 2 ^ 16 < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  DS.cs_total_out (DS.ds_strm s) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f flush ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room flush
      = (snd (dc_res s din room flush), t1, DS.cs_next_in (DS.ds_strm (fst (dc_res s din room flush))),
         DS.cs_output (DS.ds_strm (fst (dc_res s din room flush))))
    /\ rbiG w m (fst (dc_res s din room flush)) t1 (pre_out ++ DS.cs_output (DS.ds_strm s))
           (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s))).

(** ** 1. The emitter across a call boundary, at every lit_bufsize *)
Section EmCall.
  Variables (s : DS.deflate_state) (c : DS.cstrm).
  Hypothesis Et : DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s).
  Hypothesis Ed : DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s).
  Hypothesis Ha : 0 <= DS.cs_avail_out c < 2 ^ 31.
  Hypothesis Hr : DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64.

  Lemma em_core_w_call : em_core_w s -> em_core_w (DS.set_strm s c).
  Proof using Et Ed Ha Hr.
    intros H. pose proof (ecw_pbl _ H) as Pb. pose proof (ecw_lbs _ H) as Lb. pose proof (ecw_tout _ H) as To.
    destruct H. constructor.
    all: first [ assumption | (cbn [DS.set_strm DS.ds_strm DS.ds_pending_buf DS.ds_lit_bufsize] in *; lia) ].
  Qed.
End EmCall.

Lemma em_inv_w_call : forall s c, em_inv_w s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 -> DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_inv_w (DS.set_strm s c).
Proof. intros s c [H Hn] Et Ed Ha Hr. split; [exact (em_core_w_call s c Et Ed Ha Hr H) | exact Hn]. Qed.

Lemma em_core_b_w_call : forall s c, em_core_b_w s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 -> DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_b_w (DS.set_strm s c).
Proof.
  intros s c [Hc Hq] Et Ed Ha Hr. constructor; [|exact Hq].
  exact (em_inv_w_call (DS.set_pending (DS.set_pending_out s 0) 0) c Hc Et Ed Ha Hr).
Qed.

Lemma em_core_bl_w_callG : forall s c, em_core_bl_w s ->
  DS.cs_total_out c = DS.cs_total_out (DS.ds_strm s) -> DS.cs_data_type c = DS.cs_data_type (DS.ds_strm s) ->
  0 <= DS.cs_avail_out c < 2 ^ 31 -> DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out c + 2 ^ 17 < 2 ^ 64 ->
  em_core_bl_w (DS.set_strm s c).
Proof.
  intros s c [Hb | Hb] Et Ed Ha Hr.
  - left. exact (em_core_b_w_call s c Hb Et Ed Ha Hr).
  - right. destruct Hb as [L C Sy Bv]. constructor; [exact L | | exact Sy | exact Bv].
    exact (em_core_b_w_call (DS.set_level s 1) c C Et Ed Ha Hr).
Qed.

(** ** 2. RT at a call boundary, at (w, m) (B4: the per-call input bound) *)
Lemma rt_bi_g_next_call_wm : forall w m t inp ao, rt_bi_g w m t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> rt_bi_g w m (next_call_rt t inp ao).
Proof.
  intros w m t inp ao Hm Hlen Hti.
  destruct Hm as [[[H|H] L]|[H|H]].
  - left; split; [left; exact (mt_inv_next_call_g w m _ _ ao H Hlen Hti) | exact L].
  - left; split; [right; exact (fin_inv_next_call_g w m _ _ ao H Hlen Hti) | exact L].
  - right; left; exact (mt0_inv_next_call_g w m _ _ ao H Hlen Hti).
  - right; right; exact (fin0_inv_next_call_g w m _ _ ao H Hlen Hti).
Qed.

Lemma em_pairs_w_m : forall m, 1 <= m -> em_pairs_w (2 ^ (m + 6)).
Proof.
  intros m Hm. apply (em_pairs_w_mono 128); [| exact DEmitIfaceGHLB.em_pairs_w_128].
  change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
Qed.

(** ** 3. The call, levels 1-9 and level 0, every m2f flush, at (w, m) *)
Theorem m5_call_rbiG : forall w m s t pre_out pre_in flush,
  geom_ok w m -> m2f flush ->
  dst_rel s t pre_out pre_in -> rt_bi_g w m t -> RtParamsBs.bs_inv t -> em_core_bl_w s -> st4 s ->
  0 < DS.cs_avail_out (DS.ds_strm s) ->
  DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
  exists code t', RD.deflate flush t = RD.DfRet code t'
    /\ snd (SDfl.deflate_core s flush) = code
    /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
    /\ rt_bi_g w m t' /\ RtParamsBs.bs_inv t' /\ em_core_bl_w (fst (SDfl.deflate_core s flush)).
Proof.
  intros w m s t pre_out pre_in flush (Hw & Hmm) Hfl Hrel Hm Hbs [Hb|H0] Hst Hao Hroom.
  - pose proof (em_core_b_level_g s Hb) as Ls.
    destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    destruct ((m5_call_bs_g w m (em_pairs_w_m m ltac:(lia))) s t pre_out pre_in flush Hfl Hrel
                ((rt_bi_l19_g w m) t Hm ltac:(lia)) Hbs Hb Hst Hao Hroom) as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [|split; [exact (RtDeflate14Facts.deflate_bs flush t code t' E1 Hbs) | left; exact E5]].
    left. split; [exact E4|].
    destruct (dst_rel_geom _ _ _ _ E3) as (Hlev' & _). pose proof (em_core_b_level_g _ E5). lia.
  - destruct ((IRelCallL0M.m4b_call_l0m_g w m) s t pre_out pre_in flush Hfl Hrel Hm H0 Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [destruct E4 as [E4|E4]; [right; left | right; right]; exact E4|].
    split; [exact (RtDeflate14Facts.deflate_bs flush t code t' E1 Hbs) | right; exact E5].
Qed.

Lemma st4_of_dinvq6G : forall x, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G x -> st4 x.
Proof.
  intros x ((_ & P & _) & _). unfold st4.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2D6.Dp6_pat.pg6_st _ P) as [E|[E|[E|E]]]; rewrite E;
    [left | right; right; right | right; left | right; right; left]; reflexivity.
Qed.

(** ** 4. One harness call *)
Theorem dcall_rbiG : DCALL_RBIG.
Proof.
  intros w m s t pre_out pre_in din room flush Hg (Hrel & Hm & Hbs & Hem & Hst & Hq) Hb Hdl Hroom Hc1 Hc2 Hto Hfl.
  assert (Hzc : DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm s) din room)).
  { unfold DeflateSafe.dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G_zok s Hq)|]. split; [lia|]. split; [lia | exact Hb]. }
  assert (HF5 : 0 <= flush <= Z_BLOCK) by exact (m2f_range flush Hfl).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.dinvq6G_core s (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm s) din room) flush Hq Hzc HF5)
    as (Hq1 & _ & Hna & _). cbv zeta in Hq1, Hna.
  change (DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm s) din room))
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (DS.ds_strm s) din room) in Hq1, Hna.
  change (zlength (zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm s) din room))) with (zlength (map (fun v => v mod 256) din)) in Hna.
  rewrite (MEntryGz.map_mod_bytes din Hb) in Hna.
  assert (Hlen0 : 0 <= arr_len (DS.cs_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (DS.ds_strm s) din room))).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall. cbn [DS.cstrm_of_call DS.cs_input zc_input].
    rewrite arr_len_of_list. apply zlength_nonneg. }
  pose proof (S5SessLem.call_entry_of (DS.ds_strm s) din room Hb) as Hce.
  unfold dc_res.
  set (c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (DS.ds_strm s) din room) in *.
  pose proof (dst_rel_next_call_any s t pre_out pre_in c din room Hrel Hce Hlen0 Hc1) as Hrel1.
  pose proof (rt_bi_g_next_call_wm w m t din room Hm Hc1 Hc2) as Hm1.
  pose proof (bs_inv_next_call t din room Hbs) as Hbs1.
  pose proof Hce as (_ & _ & _ & _ & _ & Hca & Hcti & Hct & Hcad & Hcd).
  pose proof (em_core_bl_w_callG s c Hem Hct Hcd ltac:(rewrite Hca; lia) ltac:(rewrite Hca; exact Hto)) as Hem1.
  assert (Hao1 : 0 < DS.cs_avail_out (DS.ds_strm (DS.set_strm s c)))
    by (change (DS.ds_strm (DS.set_strm s c)) with c; rewrite Hca; lia).
  assert (Hro1 : DS.cs_total_out (DS.ds_strm (DS.set_strm s c)) + DS.cs_avail_out (DS.ds_strm (DS.set_strm s c))
                 + 2 ^ 17 < 2 ^ 64)
    by (change (DS.ds_strm (DS.set_strm s c)) with c; rewrite Hct, Hca; exact Hto).
  destruct (m5_call_rbiG w m (DS.set_strm s c) (next_call_rt t din room) _ _ flush Hg Hfl Hrel1 Hm1 Hbs1 Hem1 Hst
              Hao1 Hro1) as (code & t1 & E1 & E2 & E3 & E4 & E5 & E6).
  set (x1 := fst (SDfl.deflate_core (DS.set_strm s c) flush)) in *.
  exists t1. split.
  - unfold D4d14.rt_dcall14.
    change (RtSession.next_call_rt t din room) with (next_call_rt t din room). rewrite E1. cbv beta iota.
    pose proof E3 as (_ & _ & _ & _ & _ & (N1 & A1 & _ & _ & Sl1 & _ & Out1 & _)).
    destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Out0 & _)).
    assert (Ein1 : Chunk.zlen (RD.zs_in (RD.d_strm t1)) = DS.cs_avail_in (DS.ds_strm x1)).
    { rewrite <- Sl1.
      pose proof (arr_slice_length (DS.cs_input (DS.ds_strm x1)) (DS.cs_next_in (DS.ds_strm x1))
                    (DS.cs_avail_in (DS.ds_strm x1))) as LL.
      unfold zlength in LL. unfold Chunk.zlen. lia. }
    assert (Eu : Chunk.zlen din - DS.cs_avail_in (DS.ds_strm x1) = DS.cs_next_in (DS.ds_strm x1))
      by (unfold Chunk.zlen; unfold zlength in Hna; lia).
    assert (Em : skipn (length (RD.zs_out (RD.d_strm t))) (RD.zs_out (RD.d_strm t1))
                 = DS.cs_output (DS.ds_strm x1)).
    { rewrite Out1, Out0. apply S5SessLem.skipn_app_exact. reflexivity. }
    rewrite Ein1, Eu, Em, <- E2. reflexivity.
  - split; [exact E3|]. split; [exact E4|]. split; [exact E5|]. split; [exact E6|].
    split; [exact (st4_of_dinvq6G _ Hq1) | exact Hq1].
Qed.
