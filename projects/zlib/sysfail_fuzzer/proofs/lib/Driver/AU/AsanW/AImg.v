(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AImg to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AImg.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Require Export OSSVerify.zlib.sysfail_fuzzer.images.AsanUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Ltac zify_pre_extra ::= atop_facts.
Import ListNotations.
Open Scope Z_scope.

Definition asegs : list Segment := AsanUbsan.M.loaded_segments.
Definition a_init_pc : N := AsanUbsan.M.init_pc.
Definition a_phdrs : PhdrInfo := AsanUbsan.M.phdrs.

 
Definition a_ro_lo   : Z := AddrAUS.seg0_lo.   Definition a_ro_hi   : Z := AddrAUS.seg0_hi.
Definition a_text_lo : Z := AddrAUS.seg1_lo.   Definition a_text_hi : Z := AddrAUS.seg1_hi.
Definition a_rw1_lo  : Z := AddrAUS.seg2_lo.   Definition a_rw1_hi  : Z := AddrAUS.seg2_hi.
Definition a_rw2_lo  : Z := AddrAUS.seg3_lo.   Definition a_rw2_hi  : Z := AddrAUS.seg3_hi.

 
Definition asan_reserved : list (Z * Z) :=
  [(AddrAUS.seg0_lo, (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo))); (AddrAUS.seg1_lo, (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)));
   (AddrAUS.seg2_lo, (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo))); (AddrAUS.seg3_lo, (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))].

Lemma reservedZ_asan : reservedZ asegs = asan_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_reserved_asan :
  segments_reserved asegs =
  [(Z_to_bv 64 AddrAUS.seg0_lo, Z_to_bv 64 (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo))); (Z_to_bv 64 AddrAUS.seg1_lo, Z_to_bv 64 (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)));
   (Z_to_bv 64 AddrAUS.seg2_lo, Z_to_bv 64 (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo))); (Z_to_bv 64 AddrAUS.seg3_lo, Z_to_bv 64 (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

Lemma reserved_top_asan : reserved_top (segments_reserved asegs) = AddrAUS.img_hi.
Proof. vm_compute. reflexivity. Qed.

Lemma a_seg_flags :
  map (fun s => (Z.of_N (seg_base s), Z.of_N (seg_size s), seg_readable s, seg_writable s, seg_executable s)) asegs
  = [(AddrAUS.seg0_lo, (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo)), true, false, false); (AddrAUS.seg1_lo, (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)), true, false, true);
     (AddrAUS.seg2_lo, (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo)), true, true, false); (AddrAUS.seg3_lo, (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)), true, true, false)].
Proof. vm_compute. reflexivity. Qed.

Lemma a_find_segment_1 : forall z, 0 <= z ->
  find_segment asegs z 1 =
    if (AddrAUS.seg0_lo <=? z) && (z + 1 <=? AddrAUS.seg0_hi) then Some AsanUbsan_segment_000
    else if (AddrAUS.seg1_lo <=? z) && (z + 1 <=? AddrAUS.seg1_hi) then Some AsanUbsan_segment_001
    else if (AddrAUS.seg2_lo <=? z) && (z + 1 <=? AddrAUS.seg2_hi) then Some AsanUbsan_segment_002
    else if (AddrAUS.seg3_lo <=? z) && (z + 1 <=? AddrAUS.seg3_hi) then Some AsanUbsan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

Lemma a_ro_addr : forall a : word,
  ro_addr asegs a = ((AddrAUS.seg0_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrAUS.seg2_lo))%bool.
Proof.
   
  intros a. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.p_ro_addr a).
Qed.

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrAUS.img_lo \/ AddrAUS.img_hi <= z) ->
  find_segment asegs z n = None.
Proof.
  intros z n Hn Hz. unfold asegs, AsanUbsan.M.loaded_segments, AsanUbsan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base AsanUbsan_segment_000)) with AddrAUS.seg0_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_000)) with (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_001)) with AddrAUS.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_001)) with (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_002)) with AddrAUS.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_002)) with (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base AsanUbsan_segment_003)) with AddrAUS.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size AsanUbsan_segment_003)) with (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrAUS.seg0_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg0_lo + (addr! (AddrAUS.seg0_hi - AddrAUS.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg1_lo + (addr! (AddrAUS.seg1_hi - AddrAUS.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg2_lo + (addr! (AddrAUS.seg2_hi - AddrAUS.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrAUS.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrAUS.seg3_lo + (addr! (AddrAUS.seg3_hi - AddrAUS.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> ro_addr asegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> memory_read asegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> wview asegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> seg_rom asegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x)%Z -> mrd asegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
Notation rng_aimg RNG := (rng RNG AddrAUS.img_lo (addr! (AddrAUS.img_hi - AddrAUS.img_lo))).
