(** * ZL2.D3bL0Start —        D3 (b): level 0's start at every window and memory level ([l0_start]), the premise
      [L0Start] of mmap-port's DhStart.dh_rt_l0, in exactly its form.

    OWNER: g-residue (          ; D3 (b),           /       ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    deflateInit2's level-0 state at window [m1_w wbits] (9..15) and memory level [mem] (1..9) is M2's [m2_init0] with
    nothing fed: M2L0Keep.m2_start0's proof at gzio's geometry, with D3 (b)'s [m1_cfg0] (M1L0Session) and ZL2.D3Geom's
    [d3_geom2] for the geometry.  [l0s_w_range] / [l0s_status] / [l0s_ck] restate DhStart's [m1_w_range] /
    [reset_status] / [reset_ck] here, so this file needs no DhStart (which reads it). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import ZRTreeState DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1ClsHR M1Start M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2L0Session M2L0View.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The window, the status and the checksum at deflateInit2's state *)

Lemma l0s_w_range : forall wbits, m1_wb_ok wbits -> 9 <= m1_w wbits <= 15.
Proof.
  intros wbits Hw. unfold m1_w. cbv zeta.
  destruct (Z.ltb_spec wbits 0); [|destruct (Z.ltb_spec 15 wbits)];
    match goal with |- context [if ?b =? 8 then _ else _] => destruct (Z.eqb_spec b 8) end;
    unfold m1_wb_ok in Hw; lia.
Qed.

Lemma l0s_status : forall g wbits, d_status (deflate_reset g (m1_wrap wbits))
  = (if 15 <? wbits then GZIP_STATE else INIT_STATE).
Proof.
  intros g wbits. cbn [d_status deflate_reset]. unfold m1_wrap.
  destruct (Z.ltb_spec wbits 0); [|destruct (Z.ltb_spec 15 wbits)]; try reflexivity.
  replace (15 <? wbits) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma l0s_ck : forall g wbits, CkInv (m1_wrap wbits) (d_strm (deflate_reset g (m1_wrap wbits))).
Proof.
  intros g wbits. split; intros E; rewrite E; cbn [d_strm deflate_reset zs_adler zs_done]; vm_compute; reflexivity.
Qed.

(** ** 2. Level 0's start *)

Theorem l0_start : forall level wbits mem strategy, m1_wb_ok wbits -> 1 <= mem <= 9 -> zdefl_level level = 0 ->
  0 <= strategy <= 4 ->
  m2_init0 wbits (deflate_reset (defl_geom_wrap (m1_wrap wbits) 0 (m1_w wbits) mem strategy) (m1_wrap wbits)) [].
Proof.
  intros level wbits mem strategy Hw Hm Hl Hs.
  set (g := defl_geom_wrap (m1_wrap wbits) 0 (m1_w wbits) mem strategy).
  pose proof (l0s_w_range wbits Hw) as Hwr.
  pose proof (D3Geom.d3_geom2 (m1_wrap wbits) 0 strategy (m1_w wbits) mem Hwr Hm) as G2. fold g in G2.
  assert (Lg : dg_level g = 0) by reflexivity.
  assert (Cg : m1_cfg0 g).
  { split; [exists (mem + 7); exact G2|]. split; [exact Lg|].
    assert (Hx : 2 ^ 7 <= 2 ^ (mem + 6) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
    change (2 ^ 7) with 128 in Hx. change (2 ^ 15) with 32768 in Hx.
    unfold g, defl_geom_wrap. cbn [dg_pending_buf_size dg_sym_end dg_w_bits]. rewrite Z.shiftl_1_l. lia. }
  assert (D : DsInv g (m1_wrap wbits) 0 (fun _ => False) [] (deflate_reset g (m1_wrap wbits))).
  { apply (dsinv_init g (m1_w wbits) (mem + 7) (m1_wrap wbits) []); try reflexivity.
    - exact G2.
    - exact (l0s_ck g wbits).
    - constructor. }
  assert (Lg' : dg_level (d_cfg (deflate_reset g (m1_wrap wbits))) = 0) by exact Lg.
  split.
  { unfold m1_init0.
    split; [exact (l0s_status g wbits)|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_win _ _ _ _ _ _ D)|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_ck _ _ _ _ _ _ D)|].
    split; [exact Cg | reflexivity]. }
  split; [rewrite (l0_view_eq _ Lg'); exact D|].
  split; [split; [cbn; lia | intros p F; destruct F]|].
  split; [exact (conj treeinv_init statzero_init) | reflexivity].
Qed.
