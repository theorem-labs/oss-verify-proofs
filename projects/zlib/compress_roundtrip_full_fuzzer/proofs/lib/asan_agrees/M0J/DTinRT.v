(** * M0J.DTinRT — M0 deflate (              ,           , NEW): RT's total_in is the length of what it consumed.

    [rtin t]: [zs_totalin = |zs_done|].  It holds at RT's reset ([rtin_reset]), a call boundary keeps it
    ([rtin_next_call]), and one deflate() call keeps it ([rtin_dcall]: g-residue's RtDeflate14Facts.call_ot, whose two
    premises [rkI] and [GW] come from J2's r3 relation, [rkI_GW_of]).  With it, the harness contract's input
    bound (                  (b): dtin + |din| < 2^32, dtin = total_in mod 2^64) is the call step's
    [|zs_done| + |din| < 2^32] ([tin_bounds]).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.D4dRank asan_agrees.ZL2.D4dCall plain_halts.ZL2.D4dStored plain_halts.ZL2.D4dTot asan_agrees.ZL2.D4dTot3 asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D4d14.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition rtin (t : RD.DSt) : Prop := RD.zs_totalin (RD.d_strm t) = Chunk.zlen (RD.zs_done (RD.d_strm t)).

Lemma rtin_reset : forall g w, rtin (RD.deflate_reset g w).
Proof. intros g w. reflexivity. Qed.

Lemma rtin_next_call : forall t inp ao, rtin t -> rtin (next_call_rt t inp ao).
Proof. intros t inp ao H. exact H. Qed.

(** ** 1. [rkI] and [GW] from the r3 relation *)

Lemma pbs_g : forall a b c, RC.dg_pending_buf_size (cf_geom_g a b 15 8 c) = 65536.
Proof. intros a b c. reflexivity. Qed.

Lemma gw_of_mt : forall t, mt_inv_g 15 8 t ->
  RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
  /\ 1 <= RC.dg_w_size (RD.d_cfg t) /\ RC.dg_w_size (RD.d_cfg t) <= RD.ls_windowsize (RD.d_ls t)
  /\ 8 <= RC.dg_pending_buf_size (RD.d_cfg t) /\ RD.ls_strstart (RD.d_ls t) <= RD.ls_windowsize (RD.d_ls t).
Proof.
  intros t M.
  pose proof (mtg_bs _ _ _ M) as B. pose proof (mtg_ms _ _ _ M) as Ms. pose proof (mtg_cfg _ _ _ M) as Cf.
  pose proof (MsDefs.mi_wsize _ Ms) as Ws. pose proof (MsDefs.mi_winsize _ Ms) as Wn.
  pose proof (MsDefs.mi_room _ Ms) as Rm. pose proof (MsDefs.mi_look _ Ms) as Lk.
  split; [exact B|]. split; [lia|]. split; [lia|]. split; [rewrite Cf, pbs_g; lia | lia].
Qed.

Lemma rkI_GW_of : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> em_core_bl_w s ->
  D4dRank.rkI t /\ D4dCall.GW t.
Proof.
  intros s t pre_out pre_in (_ & _ & Hbw & Hsy & _ & _) Hm Hem.
  destruct Hsy as (Esn & Sn & _). destruct Hbw as (_ & _ & Ebv).
  assert (Biv : 0 <= DS.ds_bi_valid s <= 7).
  { destruct Hem as [Hb|H0]; [exact (ecw_biv _ (proj1 (ebw_core _ Hb))) | exact (e0w_biv _ H0)]. }
  assert (Ma_B_G : (0 <= RD.ls_matchavail (RD.d_ls t) <= 1)
                   /\ RD.ls_blockstart (RD.d_ls t) <= RD.ls_strstart (RD.d_ls t)
                   /\ 1 <= RC.dg_w_size (RD.d_cfg t) /\ RC.dg_w_size (RD.d_cfg t) <= RD.ls_windowsize (RD.d_ls t)
                   /\ 8 <= RC.dg_pending_buf_size (RD.d_cfg t)
                   /\ RD.ls_strstart (RD.d_ls t) <= RD.ls_windowsize (RD.d_ls t)).
  { destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
    - pose proof (gw_of_mt _ M) as G. split; [destruct (mtg_ma _ _ _ M) as [E|(E & _)]; lia | exact G].
    - pose proof (gw_of_mt _ M) as G. pose proof (mtg_ma _ _ _ M) as Ma.
      assert (Ma' : RD.ls_matchavail (RD.d_ls t) = 0 \/ RD.ls_matchavail (RD.d_ls t) = 1) by (destruct Ma as [E|(E & _)]; [left|right]; exact E).
      split; [lia | exact G].
    - pose proof (gw_of_mt _ (m0g_idle _ _ _ M0)) as G. pose proof (m0g_ma _ _ _ M0) as Ma.
      split; [lia | exact G].
    - pose proof (gw_of_mt _ (m0g_idle _ _ _ M0)) as G. pose proof (m0g_ma _ _ _ M0) as Ma.
      assert (Ma' : RD.ls_matchavail (RD.d_ls t) = 0) by exact Ma.
      split; [lia | exact G]. }
  destruct Ma_B_G as (Ma & B & W1 & W2 & P & S).
  split.
  - unfold D4dRank.rkI. split; [lia|]. split; [exact Ma | exact B].
  - unfold D4dCall.GW, D4dStored.SV. split; [lia|]. split; [exact W1|]. split; [exact W2|]. split; [exact P | exact S].
Qed.

(** ** 2. One call keeps [rtin] *)

Lemma rtin_deflate : forall f t0 c t1, D4dRank.rkI t0 -> D4dCall.GW t0 -> 0 <= RD.zs_availout (RD.d_strm t0) ->
  RD.deflate f t0 = RD.DfRet c t1 -> rtin t0 -> rtin t1.
Proof.
  intros f t0 c t1 Hi Hg Ha E H.
  destruct (RtDeflate14Facts.call_ot f t0 c t1 Hi Hg Ha E) as (_ & T).
  destruct (T Ha) as (_ & Ti). unfold rtin in *. lia.
Qed.

Lemma rtin_dcall : forall s t pre_out pre_in din room flush rc t1 used made,
  dst_rel s t pre_out pre_in -> rt_bi_g 15 8 t -> em_core_bl_w s -> 0 <= room -> rtin t ->
  D4d14.rt_dcall14 RD.deflate t din room flush = (rc, t1, used, made) -> rtin t1.   (* [fb14] the 1.4 call (zo14RT's) *)
Proof.
  intros s t pre_out pre_in din room flush rc t1 used made Hrel Hm Hem Hr H E.
  destruct (rkI_GW_of s t pre_out pre_in Hrel Hm Hem) as (Hi & Hg).
  unfold D4d14.rt_dcall14 in E.
  change (RtSession.next_call_rt t din room) with (next_call_rt t din room) in E.
  destruct (RD.deflate flush (next_call_rt t din room)) as [c t1'|] eqn:Ed.
  - injection E as _ <- _ _.
    exact (rtin_deflate flush (next_call_rt t din room) c t1' Hi Hg Hr Ed (rtin_next_call t din room H)).
  - injection E as _ <- _ _. exact H.
Qed.

(** ** 3. The contract bound in the call step's terms *)

(** [total_in < 2^64] is S5's (strm_rel's total_in and dinvq6's zstrm_okP) *)
Lemma tin_bounds : forall t din, rtin t -> RD.zs_totalin (RD.d_strm t) < 2 ^ 64 ->
  RD.zs_totalin (RD.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen din < 2 ^ 32
  /\ RD.zs_totalin (RD.d_strm t) + Chunk.zlen din < 2 ^ 64.
Proof.
  intros t din H Hlt B. unfold rtin in H.
  assert (L0 : 0 <= Chunk.zlen (RD.zs_done (RD.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (L1 : 0 <= Chunk.zlen din) by (unfold Chunk.zlen; lia).
  rewrite Z.mod_small in B by lia. lia.
Qed.
