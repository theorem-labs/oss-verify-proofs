(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: reach and dreach over memory levels 1 to 9, made from the reach and dreach definitions of ZDeflate/DeflateSafe.v, with new lemmas. *)
(** reach / dreach over EVERY memory level the model accepts.
    ZDeflate/DeflateSafe.v's dreach once carried the premise 5 <= memlevel in DR_init, so a premise built on
    dreach / reach covered memory levels 5..9, while deflateInit2_ accepts 1..9 and the round trip decodes 1..9.
    Here:
    1. dreachg / reachg: the same three steps (init, deflate, setdict) with the init premise 1 <= memlevel <= 9;
    2. THE BRIDGE: dreach s -> dreachg s and reach -> reachg (the old premise list is a case of the new one), and the
       case lemmas: a statement proved over dreachg / reachg gives the same statement over dreach / reach;
    3. the exact place of the old one: dreachl lo (init premise lo <= memlevel <= 9); dreachg = dreachl 1,
       and dreachl is antitone in lo;
    4. DRg_init_any: the init premise is implied by the model's accept test (drepg_dinit.v dini_accept), so dreachg
       is "reachable from ANY successful deflateInit2_m call". *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import Deflate FillWinModel SendModel RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.CovSrc Require Import drepg_form drepg_dinit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** * 1. dreach / reach over memory levels 1..9 *)
Inductive dreachg : deflate_state -> Prop :=
| DRg_init : forall zc level method wb memlevel strategy chs s zr,
    1 <= memlevel <= 9 ->
    dpure (deflateInit2_m dhooks zc level method wb memlevel strategy) chs = Some (Some s, zr) -> dreachg s
| DRg_deflate : forall s zc flush s' zr,
    dreachg s -> dcall_wf zc -> 0 <= flush < 16 ->
    deflate_m s zc flush = (s', zr) -> dreachg s'
| DRg_setdict : forall s zc dict s' zr,
    dreachg s -> zstrm_okP (zc_strm zc) -> bytes_okP dict -> 0 < zlength dict < 2 ^ 32 ->
    deflateSetDictionary_m s zc dict = (s', zr) -> dreachg s'.

Definition reachg (ds : deflate_state) (zc : ZCall) (flush : Z) : Prop :=
  dreachg ds /\ dcall_wf zc /\ 0 <= flush < 16.

(** the init premise is the model's own accept test *)
Lemma DRg_init_any : forall zc level method wb memlevel strategy chs s zr,
  dpure (deflateInit2_m dhooks zc level method wb memlevel strategy) chs = Some (Some s, zr) -> dreachg s.
Proof.
  intros zc level method wb memlevel strategy chs s zr H.
  destruct (dini_accept zc level method wb memlevel strategy chs s zr H) as [Hm _].
  exact (DRg_init zc level method wb memlevel strategy chs s zr Hm H).
Qed.

(** * 2. THE BRIDGE *)
Theorem dreach_bridge : forall s, dreach s -> dreachg s.
Proof.
  intros s Hr.
  induction Hr as [zc level method wb memlevel strategy chs s zr H | s zc flush s' zr Hr IH Hzc Hfl E
                  | s zc dict s' zr Hr IH Hz Hb Hl E].
  - exact (DRg_init_any zc level method wb memlevel strategy chs s zr H).
  - exact (DRg_deflate s zc flush s' zr IH Hzc Hfl E).
  - exact (DRg_setdict s zc dict s' zr IH Hz Hb Hl E).
Qed.

Theorem reach_bridge : forall ds zc flush, reach ds zc flush -> reachg ds zc flush.
Proof.
  intros ds zc flush (Hr & Hz & Hf). split; [exact (dreach_bridge ds Hr)| split; assumption].
Qed.

(** every statement over the old premise is a case of the same statement over the new one *)
Lemma dreachg_case : forall (Q : deflate_state -> Prop),
  (forall s, dreachg s -> Q s) -> forall s, dreach s -> Q s.
Proof. intros Q HQ s Hr. exact (HQ s (dreach_bridge s Hr)). Qed.

Lemma reachg_case : forall (Q : deflate_state -> ZCall -> Z -> Prop),
  (forall ds zc flush, reachg ds zc flush -> Q ds zc flush) -> forall ds zc flush, reach ds zc flush -> Q ds zc flush.
Proof. intros Q HQ ds zc flush Hr. exact (HQ ds zc flush (reach_bridge ds zc flush Hr)). Qed.

(** * 3. The exact place of the old premise: a lower memory-level bound as a parameter *)
Inductive dreachl (lo : Z) : deflate_state -> Prop :=
| DRl_init : forall zc level method wb memlevel strategy chs s zr,
    lo <= memlevel <= 9 ->
    dpure (deflateInit2_m dhooks zc level method wb memlevel strategy) chs = Some (Some s, zr) -> dreachl lo s
| DRl_deflate : forall s zc flush s' zr,
    dreachl lo s -> dcall_wf zc -> 0 <= flush < 16 ->
    deflate_m s zc flush = (s', zr) -> dreachl lo s'
| DRl_setdict : forall s zc dict s' zr,
    dreachl lo s -> zstrm_okP (zc_strm zc) -> bytes_okP dict -> 0 < zlength dict < 2 ^ 32 ->
    deflateSetDictionary_m s zc dict = (s', zr) -> dreachl lo s'.

Lemma dreachl_mono : forall lo lo' s, lo <= lo' -> dreachl lo' s -> dreachl lo s.
Proof.
  intros lo lo' s Hle Hr.
  induction Hr as [zc level method wb memlevel strategy chs s zr Hm H | s zc flush s' zr Hr IH Hzc Hfl E
                  | s zc dict s' zr Hr IH Hz Hb Hl E].
  - apply (DRl_init lo zc level method wb memlevel strategy chs s zr); [lia| exact H].
  - exact (DRl_deflate lo s zc flush s' zr IH Hzc Hfl E).
  - exact (DRl_setdict lo s zc dict s' zr IH Hz Hb Hl E).
Qed.

Theorem dreach_iff_l5 : forall s, dreach s <-> dreachl 1 s.
Proof.
  intros s. split; intros Hr.
  - induction Hr as [zc level method wb memlevel strategy chs s zr H | s zc flush s' zr Hr IH Hzc Hfl E
                    | s zc dict s' zr Hr IH Hz Hb Hl E].
    + destruct (dini_accept zc level method wb memlevel strategy chs s zr H) as [Hm _].
      apply (DRl_init 1 zc level method wb memlevel strategy chs s zr); [lia| exact H].
    + exact (DRl_deflate 1 s zc flush s' zr IH Hzc Hfl E).
    + exact (DRl_setdict 1 s zc dict s' zr IH Hz Hb Hl E).
  - induction Hr as [zc level method wb memlevel strategy chs s zr Hm H | s zc flush s' zr Hr IH Hzc Hfl E
                    | s zc dict s' zr Hr IH Hz Hb Hl E].
    + exact (DR_init zc level method wb memlevel strategy chs s zr H).
    + exact (DR_deflate s zc flush s' zr IH Hzc Hfl E).
    + exact (DR_setdict s zc dict s' zr IH Hz Hb Hl E).
Qed.

Theorem dreachg_iff_l1 : forall s, dreachg s <-> dreachl 1 s.
Proof.
  intros s. split; intros Hr.
  - induction Hr as [zc level method wb memlevel strategy chs s zr Hm H | s zc flush s' zr Hr IH Hzc Hfl E
                    | s zc dict s' zr Hr IH Hz Hb Hl E].
    + exact (DRl_init 1 zc level method wb memlevel strategy chs s zr Hm H).
    + exact (DRl_deflate 1 s zc flush s' zr IH Hzc Hfl E).
    + exact (DRl_setdict 1 s zc dict s' zr IH Hz Hb Hl E).
  - induction Hr as [zc level method wb memlevel strategy chs s zr Hm H | s zc flush s' zr Hr IH Hzc Hfl E
                    | s zc dict s' zr Hr IH Hz Hb Hl E].
    + exact (DRg_init zc level method wb memlevel strategy chs s zr Hm H).
    + exact (DRg_deflate s zc flush s' zr IH Hzc Hfl E).
    + exact (DRg_setdict s zc dict s' zr IH Hz Hb Hl E).
Qed.

(** the bridge again, through the parameter (a second route, as a check of section 2) *)
Lemma dreach_bridge_l : forall s, dreach s -> dreachg s.
Proof.
  intros s Hr. apply dreachg_iff_l1. apply dreach_iff_l5. exact Hr.
Qed.

(** * 4. The init state of every reachable chain carries the general setting fields (drepg_dinit) *)
Lemma DRg_init_DSFg : forall zc level method wb memlevel strategy chs s zr,
  dpure (deflateInit2_m dhooks zc level method wb memlevel strategy) chs = Some (Some s, zr) ->
  dreachg s /\ dset_ok (dset_of_init level wb memlevel strategy) /\ DSFg (dset_of_init level wb memlevel strategy) s.
Proof.
  intros zc level method wb memlevel strategy chs s zr H.
  split; [exact (DRg_init_any zc level method wb memlevel strategy chs s zr H)|].
  exact (dini_DSFg zc level method wb memlevel strategy chs s zr H).
Qed.

Print Assumptions DRg_init_any.

Print Assumptions dreach_bridge.

Print Assumptions reach_bridge.

Print Assumptions dreachg_case.

Print Assumptions reachg_case.

Print Assumptions dreachl_mono.

Print Assumptions dreach_iff_l5.

Print Assumptions dreachg_iff_l1.

Print Assumptions dreach_bridge_l.

Print Assumptions DRg_init_DSFg.
