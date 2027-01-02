(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D3Geom —       's deflate half, D3 (mmap-port,           ): RT's deflate geometry at every window and
      memory level the round-trip harness can pick.

    - [d3_geom2]: [defl_geom_wrap wrap lv w m st] is a [GeomOk2] geometry at [(w, m + 7)] for every window 9..15
      and memory level 1..9, at every wrap, level and strategy.  J2's [M1Start.m1_geom2] is its case w = 15, m = 8.
    - [d3_init2]: [defl_init2] at the harness's deflateInit2 arguments (level -1..9, method 8, windowBits zlib
      8..15, raw -15..-9, gzip 25..31, memory level 1..9, strategy 0..4) is exactly that geometry, with the
      window read as [d3_w] (8 read as 9) and the wrap as [d3_wrap].  D3a (GeomProbeZ) checked [defl_init2]
      against zlib's own deflateInit2 at every one of these settings, at 1.3.1 and 1.4.

    NEW.  TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwTally.
Local Open Scope Z_scope.

(** ** 1. Every harness geometry is a GeomOk2 geometry *)

Lemma d3_geom2 : forall wrap lv st w m, 9 <= w <= 15 -> 1 <= m <= 9 ->
  GeomOk2 (defl_geom_wrap wrap lv w m st) w (m + 7).
Proof.
  intros wrap lv st w m Hw Hm.
  assert (Ew : w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  assert (Em : m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7 \/ m = 8 \/ m = 9) by lia.
  clear Hw Hm.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst;
    (constructor; [constructor|..]); unfold defl_geom_wrap; cbn - [Z.pow];
    first [ vm_compute; reflexivity | vm_compute; intros C; discriminate C | lia ].
Qed.

(** ** 2. deflateInit2 at the harness's arguments *)

(** zlib 8..15, raw -15..-9, gzip 25..31: what the settings decoder gives deflateInit2. *)
Definition d3_wb_ok (wb : Z) : Prop := (8 <= wb <= 15) \/ (-15 <= wb <= -9) \/ (25 <= wb <= 31).

Definition d3_wrap (wb : Z) : Z := if wb <? 0 then 0 else if 15 <? wb then 2 else 1.

Definition d3_w (wb : Z) : Z :=
  let w := if wb <? 0 then - wb else if 15 <? wb then wb - 16 else wb in
  if w =? 8 then 9 else w.

Local Ltac leb_true :=
  repeat match goal with
  | |- context [Z.leb ?a ?b] => rewrite (proj2 (Z.leb_le a b)) by lia
  end.

Lemma d3_init2 : forall level wb m st,
  -1 <= level <= 9 -> d3_wb_ok wb -> 1 <= m <= 9 -> 0 <= st <= 4 ->
  defl_init2 level 8 wb m st = Some (defl_geom_wrap (d3_wrap wb) (zdefl_level level) (d3_w wb) m st).
Proof.
  intros level wb m st Hl Hwb Hm Hs.
  assert (Hzl : 0 <= zdefl_level level <= 9)
    by (unfold zdefl_level; destruct (Z.eqb_spec level (-1)); lia).
  assert (E : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15
              \/ wb = -15 \/ wb = -14 \/ wb = -13 \/ wb = -12 \/ wb = -11 \/ wb = -10 \/ wb = -9
              \/ wb = 25 \/ wb = 26 \/ wb = 27 \/ wb = 28 \/ wb = 29 \/ wb = 30 \/ wb = 31)
    by (unfold d3_wb_ok in Hwb; lia).
  clear Hwb.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst wb;
    unfold defl_init2, defl_wrap, defl_args_ok, d3_wrap, d3_w; cbn - [zdefl_level defl_geom_wrap Z.leb];
    leb_true; cbn - [zdefl_level defl_geom_wrap]; reflexivity.
Qed.

(** ** 3. Both together: the geometry deflateInit2 builds at a harness setting is GeomOk2 *)

Lemma d3_w_range : forall wb, d3_wb_ok wb -> 9 <= d3_w wb <= 15.
Proof.
  intros wb Hwb. unfold d3_wb_ok in Hwb. unfold d3_w. cbv zeta.
  destruct (Z.ltb_spec wb 0); [|destruct (Z.ltb_spec 15 wb)]; cbv iota;
    match goal with |- context [if ?c =? 8 then _ else _] => destruct (Z.eqb_spec c 8) end; lia.
Qed.

Theorem d3_init2_geom2 : forall level wb m st g,
  -1 <= level <= 9 -> d3_wb_ok wb -> 1 <= m <= 9 -> 0 <= st <= 4 ->
  defl_init2 level 8 wb m st = Some g ->
  g = defl_geom_wrap (d3_wrap wb) (zdefl_level level) (d3_w wb) m st
  /\ GeomOk2 g (d3_w wb) (m + 7).
Proof.
  intros level wb m st g Hl Hwb Hm Hs E.
  rewrite (d3_init2 level wb m st Hl Hwb Hm Hs) in E. injection E as <-.
  split; [reflexivity|].
  apply d3_geom2; [exact (d3_w_range wb Hwb) | exact Hm].
Qed.

