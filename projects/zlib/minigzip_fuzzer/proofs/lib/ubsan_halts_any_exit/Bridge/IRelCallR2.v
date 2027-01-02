(** * Bridge.IRelCallR2 — J2-M4: the PROPOSED r2 statements (statement issue (3), the trailer) and their proofs at
      levels 1-9 (            , 2026-11-03)

    r2 = r1 with RT's after-trailer state allowed between calls: [mt_inv t] becomes [mt_inv t \/ fin_inv t]
    (IRelCallF.fin_inv: wrap -1, FINISH_STATE, no lookahead, mt_inv once wrap is put back) in [M4a] and [M4b], premise
    and conclusion.  em_core_b stays r1.  [M4a_boundary_r2] keeps M4a r1's two extra premises (IRelCallA).
    [M4b_call_r2_l19] is [M4b_call_r2] with the step premise [1 <= level] (TL 22:51Z). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallF IRelCallT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The statements                                                        *)
(* ------------------------------------------------------------------------- *)

Definition M4a_boundary_r2 : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) ->
    call_entry (DS.ds_strm s) c (RD.zs_in (RD.d_strm t) ++ extra) ao ->
    0 <= arr_len (DS.cs_input c) ->
    Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 32 ->
    RD.zs_totalin (RD.d_strm t) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 64 ->
    dst_rel (DS.set_strm s c) (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s)))
    /\ (mt_inv (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
        \/ fin_inv (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)).

Definition M4b_call_r2 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (SDfl.deflate_core s flush)).

(** The levels 1-9 step. *)
Definition M4b_call_r2_l19 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> (mt_inv t \/ fin_inv t) -> em_core_b s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    1 <= RC.dg_level (RD.d_cfg t) ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (SDfl.deflate_core s flush)).

(* ------------------------------------------------------------------------- *)
(* 2.  (a) at r2                                                             *)
(* ------------------------------------------------------------------------- *)

(** IRelCallA's two halves, apart: the relation does not read mt_inv, mt_inv does not read the relation. *)
Lemma dst_rel_next_call : forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in ->
    call_entry (DS.ds_strm s) c (RD.zs_in (RD.d_strm t) ++ extra) ao ->
    0 <= arr_len (DS.cs_input c) ->
    Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 32 ->
    dst_rel (DS.set_strm s c) (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s))).
Proof.
  intros s t pre_out pre_in c extra ao (Hg & Hl & Hb & Hs & Ht & Hst)
    (Ein & Ebyte & Enext & Eavail & Eout & Eao & Eti & Eto & Ead & Edt) Hlen0 Hlen.
  set (inp := RD.zs_in (RD.d_strm t) ++ extra) in *.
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

Lemma mt_inv_next_call : forall t inp ao, mt_inv t ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen inp < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao Hmt Hlen Hti.
  assert (Hc : RD.d_cfg (next_call_rt t inp ao) = RD.d_cfg t) by reflexivity.
  assert (Hw' : RD.d_wrap (next_call_rt t inp ao) = RD.d_wrap t) by reflexivity.
  assert (Hl' : RD.d_ls (next_call_rt t inp ao) = RD.d_ls t) by reflexivity.
  assert (Hd : RD.zs_done (RD.d_strm (next_call_rt t inp ao)) = RD.zs_done (RD.d_strm t)) by reflexivity.
  assert (Hi : RD.zs_in (RD.d_strm (next_call_rt t inp ao)) = inp) by reflexivity.
  assert (Hti' : RD.zs_totalin (RD.d_strm (next_call_rt t inp ao)) = RD.zs_totalin (RD.d_strm t)) by reflexivity.
  destruct Hmt as [Lv Cfg Wr Rb Ms Fa Sw Win Ma Ml Bs Hw Slid Inl Pend Strat].
  pose proof (ms_inv_frame t _ Hc Hl' Ms) as Ms'.
  constructor; unfold RK.ms_fast_inv, RK.ms_slow_inv, rb_ok in *; rewrite ?Hc, ?Hw', ?Hl', ?Hd, ?Hi, ?Hti';
    try assumption.
  destruct Rb as (W & T0 & _). split; [exact W|]. split; [exact T0| exact Hti].
Qed.

Lemma fin_inv_next_call : forall t inp ao, fin_inv t ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen inp < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao (W & S & L & M) Hlen Hti. split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact (mt_inv_next_call (RD.setD_wrap (- RD.d_wrap t) t) inp ao M Hlen Hti).
Qed.

Theorem m4a_boundary_r2 : M4a_boundary_r2.
Proof.
  intros s t pre_out pre_in c extra ao Hrel Hm Hce Hlen0 Hlen Hti.
  split; [exact (dst_rel_next_call s t pre_out pre_in c extra ao Hrel Hce Hlen0 Hlen)|].
  destruct Hm as [Hmt|Hfin]; [left; exact (mt_inv_next_call _ _ ao Hmt Hlen Hti)
                             | right; exact (fin_inv_next_call _ _ ao Hfin Hlen Hti)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  (b) at r2, levels 1-9                                                 *)
(* ------------------------------------------------------------------------- *)

Theorem m4b_call_r2_levels_1_9 : M4b_call_r2_l19.
Proof. exact m4b_call_r2_l19. Qed.

(** em_core_b carries em_core's [ec_level : 1 <= level <= 9], so the step premise follows from M4b's own premises:
    [M4b_call_r2] holds as stated.  NOTE: for the same reason it says nothing at level 0 (no level-0 state is in
    em_core_b); level 0 needs a sibling of em_core_b in the statement (               ). *)
Lemma em_core_b_level : forall s, em_core_b s -> 1 <= DS.ds_level s <= 9.
Proof. intros s [[Hc _] _]. exact (ec_level _ Hc). Qed.

Theorem m4b_call_r2 : M4b_call_r2.
Proof.
  intros s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
  pose proof (em_core_b_level s Hb) as Hl.
  exact (m4b_call_r2_l19 s t pre_out pre_in flush Hfl Hrel Hm Hb Hst Hao Hroom ltac:(rewrite <- Hlev; lia)).
Qed.
