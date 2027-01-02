(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallR2 — J2-M4: the PROPOSED r2 statements (statement issue (3), the trailer) and their proofs at
      levels 1-9 (            ,           )

    r2 = r1 with RT's after-trailer state allowed between calls: [mt_inv t] becomes [mt_inv t \/ fin_inv t]
    (IRelCallF.fin_inv: wrap -1, FINISH_STATE, no lookahead, mt_inv once wrap is put back) in [M4a] and [M4b], premise
    and conclusion.  em_core_b stays r1.  [M4a_boundary_r2] keeps M4a r1's two extra premises (IRelCallA).
    [M4b_call_r2_l19] is [M4b_call_r2] with the step premise [1 <= level] (         ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallB
  Core.Bridge.IRelCallD Core.Bridge.IRelCallHG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The statements                                                        *)
(* ------------------------------------------------------------------------- *)

Definition M4a_boundary_r2_g (w m : Z) : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> (mt_inv_g w m t \/ fin_inv_g w m t) ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) + 2 ^ 16 < 2 ^ 32 ->
    RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) < 2 ^
      64 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ (mt_inv_g w m (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao)
        \/ fin_inv_g w m (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao)).

Definition M4a_boundary_r2 : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) + 2 ^ 16 < 2 ^ 32 ->
    RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) < 2 ^
      64 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ (mt_inv (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao)
        \/ fin_inv (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao)).

Definition M4b_call_r2_g (w m : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv_g w m t \/ fin_inv_g w m t) -> em_core_b_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Definition M4b_call_r2 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

(** The levels 1-9 step. *)
(** The levels 1-9 step. *)
Definition M4b_call_r2_l19_g (w m : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv_g w m t \/ fin_inv_g w m t) -> em_core_b_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Definition M4b_call_r2_l19 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

(* ------------------------------------------------------------------------- *)
(* 2.  (a) at r2                                                             *)
(* ------------------------------------------------------------------------- *)

(** IRelCallA's two halves, apart: the relation does not read mt_inv, mt_inv does not read the relation. *)
Lemma dst_rel_next_call : forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) + 2 ^ 16 < 2 ^ 32 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s))).
Proof.
  intros s t pre_out pre_in c extra ao (Hg & Hl & Hb & Hs & Ht & Hst)
    (Ein & Ebyte & Enext & Eavail & Eout & Eao & Eti & Eto & Ead & Edt) Hlen0 Hlen.
  set (inp := RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) in *.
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

Lemma mt_inv_next_call_g : forall w m t inp ao, mt_inv_g w m t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt_inv_g w m (next_call_rt t inp ao).
Proof.
  intros w m t inp ao Hmt Hlen Hti.
  assert (Hc : RtDeflate14.d_cfg (next_call_rt t inp ao) = RtDeflate14.d_cfg t) by reflexivity.
  assert (Hw' : RtDeflate14.d_wrap (next_call_rt t inp ao) = RtDeflate14.d_wrap t) by reflexivity.
  assert (Hl' : RtDeflate14.d_ls (next_call_rt t inp ao) = RtDeflate14.d_ls t) by reflexivity.
  assert (Hd : RtDeflate14.zs_done (RtDeflate14.d_strm (next_call_rt t inp ao)) = RtDeflate14.zs_done
    (RtDeflate14.d_strm t)) by reflexivity.
  assert (Hi : RtDeflate14.zs_in (RtDeflate14.d_strm (next_call_rt t inp ao)) = inp) by reflexivity.
  assert (Hti' : RtDeflate14.zs_totalin (RtDeflate14.d_strm (next_call_rt t inp ao)) = RtDeflate14.zs_totalin
    (RtDeflate14.d_strm t)) by reflexivity.
  destruct Hmt as [Geo Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend Strat].
  pose proof (ms_inv_frame t _ Hc Hl' Ms) as Ms'.
  constructor; unfold RiskIface.ms_fast_inv, RiskIface.ms_slow_inv, rb_ok in *; rewrite ?Hc, ?Hw', ?Hl', ?Hd, ?Hi,
    ?Hti';
    try assumption.
  - destruct Rb as (W & T0 & _). split; [exact W|]. split; [exact T0| exact Hti].
  - (* B4: the block is untouched by a new call; the call's input is the new one *)
    split; [exact (blk_ok_frame t _ Hl' eq_refl (proj1 Inl)) | exact Hlen].
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_next_call : forall t inp ao, mt_inv t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao Hm Hl Ht. destruct (k3_cfg_of_mt t Hm) as (_ & W).
  destruct (k3_mtfin_of_g (next_call_rt t inp ao)
              (or_introl (mt_inv_next_call_g 15 8 t inp ao (mt_inv_to_g t Hm) Hl Ht)) W) as [H|H];
    [exact H | exfalso].
  destruct H as (Hw & _). pose proof (mt_wrap _ Hm). change (RtDeflate14.d_wrap (next_call_rt t inp ao)) with
    (RtDeflate14.d_wrap t) in Hw.
  lia.
Qed.

Lemma fin_inv_next_call_g : forall w m t inp ao, fin_inv_g w m t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin_inv_g w m (next_call_rt t inp ao).
Proof.
  intros w m t inp ao (W & S & L & M) Hlen Hti. split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact ((mt_inv_next_call_g w m) (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t) inp ao M Hlen Hti).
Qed.
(* Corollary of the general lemma above. *)
Lemma fin_inv_next_call : forall t inp ao, fin_inv t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao Hf Hl Ht. destruct (k3_cfg_of_fin t Hf) as (_ & W).
  destruct (k3_mtfin_of_g (next_call_rt t inp ao)
              (or_intror (fin_inv_next_call_g 15 8 t inp ao (k3_fin_to_g t Hf) Hl Ht)) W) as [H|H];
    [exfalso | exact H].
  pose proof (mt_wrap _ H) as Hw. destruct Hf as (Hw0 & _).
  change (RtDeflate14.d_wrap (next_call_rt t inp ao)) with (RtDeflate14.d_wrap t) in Hw. lia.
Qed.

Theorem m4a_boundary_r2_g : forall w m, (M4a_boundary_r2_g w m).
Proof.
  intros w m s t pre_out pre_in c extra ao Hrel Hm Hce Hlen0 Hlen Hti.
  split; [exact (dst_rel_next_call s t pre_out pre_in c extra ao Hrel Hce Hlen0 Hlen)|].
  destruct Hm as [Hmt|Hfin]; [left; exact ((mt_inv_next_call_g w m) _ _ ao Hmt Hlen Hti)
                             | right; exact ((fin_inv_next_call_g w m) _ _ ao Hfin Hlen Hti)].
Qed.
(* Corollary of the general lemma above. *)
Theorem m4a_boundary_r2 : M4a_boundary_r2.
Proof.
  intros s t pre_out pre_in c extra ao Hd Hmf Hc Hn Hl Ht.
  destruct (k3_cfg_of_mtfin t Hmf) as (_ & W).
  destruct (m4a_boundary_r2_g 15 8 s t pre_out pre_in c extra ao Hd (k3_mtfin_to_g t Hmf) Hc Hn Hl Ht) as (D & G).
  split; [exact D|]. apply k3_mtfin_of_g; [exact G | exact W].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  (b) at r2, levels 1-9                                                 *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_r2_levels_1_9_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> (M4b_call_r2_l19_g w m).
Proof. intros w m EP. exact (m4b_call_r2_l19_g w m EP). Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_r2_levels_1_9 : M4b_call_r2_l19.
Proof.
  intros s t pre_out pre_in flush Hf Hd Hmf Hb Hst Ha Hr Hl.
  destruct (k3_cfg_of_mtfin t Hmf) as (C & W).
  destruct (m4b_call_r2_levels_1_9_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hf Hd
              (k3_mtfin_to_g t Hmf) (em_core_b_to_w s Hb) Hst Ha Hr Hl) as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_deflate _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.

(** em_core_b carries em_core's [ec_level : 1 <= level <= 9], so the step premise follows from M4b's own premises:
    [M4b_call_r2] holds as stated.  NOTE: for the same reason it says nothing at level 0 (no level-0 state is in
    em_core_b); level 0 needs a sibling of em_core_b in the statement (               ). *)
(** em_core_b_w carries em_core's [ecw_level : 1 <= level <= 9], so the step premise follows from M4b's own premises:
    [M4b_call_r2_g] holds as stated.  NOTE: for the same reason it says nothing at level 0 (no level-0 state is in
    em_core_b_w); level 0 needs a sibling of em_core_b_w in the statement (               ). *)
Lemma em_core_b_level_g : forall s, em_core_b_w s -> 1 <= ubsan_halts.Z.DeflateState.ds_level s <= 9.
Proof. intros s [[Hc _] _]. exact (ecw_level _ Hc). Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma em_core_b_level : forall s, em_core_b s -> 1 <= ubsan_halts.Z.DeflateState.ds_level s <= 9.
Proof.
  intros. first [ eapply em_core_b_level_g; via_g_close
    | apply s5_geom_of_g; eapply em_core_b_level_g; via_g_close ].
Qed.

Theorem m4b_call_r2_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> (M4b_call_r2_g w m).
Proof.
  intros w m EP s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof (em_core_b_level_g s Hb) as Hl.
  exact ((m4b_call_r2_l19_g w m EP) s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom ltac:(rewrite <- Hlev; lia)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_r2 : M4b_call_r2.
Proof.
  intros s t pre_out pre_in flush Hf Hd Hmf Hb Hst Ha Hr.
  destruct (k3_cfg_of_mtfin t Hmf) as (C & W).
  destruct (m4b_call_r2_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hf Hd
              (k3_mtfin_to_g t Hmf) (em_core_b_to_w s Hb) Hst Ha Hr) as (code & t' & E & Hc & D & G & B).
  pose proof (k3_cfg_deflate _ _ _ _ E) as Ec.
  exists code, t'. split; [exact E|]. split; [exact Hc|]. split; [exact D|].
  split; [apply k3_mtfin_of_g; [exact G | rewrite Ec; exact W]|].
  apply (k3_emb_of_rel _ _ _ _ D); [rewrite Ec; exact C | exact B].
Qed.
