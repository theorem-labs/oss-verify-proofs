(** * J2M1.M1L0Start — M1's start at level 0 (pc-inflate,           ): the state defl_new returns at level 0, any
      strategy, zlib or gzip framing, is [m1_init0] with nothing fed.         's [M1Start] lemmas give the geometry
      and SwInit's [dsinv_init] the window and checksum facts. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Start M1ClsHR M1L0Session.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem m1_start0 : M1_start0.
Proof.
  intros level wbits strategy t0 Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_l0_b in Hcls. apply Z.eqb_eq in Hcls.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = 0)
    by (unfold g; cbn [dg_level defl_geom_wrap]; rewrite m1_zdefl_idem; exact Hcls).
  assert (D : DsInv g (m1_wrap wbits) 0 (fun _ => False) [] (deflate_reset g (m1_wrap wbits))).
  { apply (dsinv_init g 15 15 (m1_wrap wbits) []); try reflexivity.
    - apply m1_geom2.
    - destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute; reflexivity.
    - constructor. }
  split; [exact (m1_wb_ok_1531 _ Hw)|]. left. unfold m1_init0. rewrite Wg.
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (di_win _ _ _ _ _ _ D)|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (di_ck _ _ _ _ _ _ D)|].
  change (d_cfg (deflate_reset g (m1_wrap wbits))) with g.
  split.
  (* D3 (b) (g-residue): gzio's geometry is one of m1_cfg0's *)
  - apply m1_cfg0_gzio; [apply m1_geom2 | exact Lg | reflexivity | reflexivity | reflexivity].
  - destruct Hw as [-> | ->]; reflexivity.
Qed.
